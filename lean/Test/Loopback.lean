import HttpLean.Transport

open HttpLean Std Std.Async

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def requireOk (result : Except HttpLean.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def loopback (port : UInt16) : Std.Net.SocketAddress :=
  .v4 { addr := .ofParts 127 0 0 1, port }

private def portOf : Std.Net.SocketAddress → UInt16
  | .v4 address => address.port
  | .v6 address => address.port

private def application (requests : Std.Mutex Nat) : HttpLean.Server.Application := {
  handle := fun incoming => do
    requests.atomically do modify (· + 1)
    if incoming.path == #["json"] then
      match ← HttpLean.Server.jsonBody (α := Nat) incoming 1024 with
      | .ok number => pure (HttpLean.Server.json 200 (number + 1))
      | .error response => pure response
    else if incoming.path == #["bytes"] then
      match ← HttpLean.Server.readBody incoming (8 * 1024 * 1024) with
      | .ok bytes => pure { status := 200, body := bytes }
      | .error response => pure response
    else pure (HttpLean.Server.text 200 "loopback")
}

private def plain : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 8
  let address ← listener.getSockName
  let requests ← Std.Mutex.new 0
  let server ← Async.toIO do
    let socket ← listener.accept
    ContextAsync.run (Std.Http.Server.serveConnection socket (application requests) {})
  let client ← HttpLean.Transport.create
  let url := s!"http://127.0.0.1:{portOf address}"
  try
    check ((← requireOk (← client.send { url := url ++ "/" })).body == "loopback".toUTF8) "plain GET"
    check ((← requireOk (← client.send {
      url := url ++ "/json", method := "POST"
      headers := #[("content-type", "application/json")], body := "41".toUTF8
    })).body == "42".toUTF8) "plain JSON POST/reuse"
    check ((← requireOk (← client.send { url := url ++ "/", method := "HEAD" })).body.isEmpty) "plain HEAD"
    let maximum := ByteArray.mk (Array.replicate (8 * 1024 * 1024) 42)
    let response ← requireOk (← client.send { url := url ++ "/bytes", method := "PUT", body := maximum })
    check (response.body == maximum) "maximum configured plaintext body"
  finally client.close
  (Async.ofAsyncTask server).block
  check ((← requests.atomically get) == 4) "all requests shared accepted connection"

private def deadline : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 1
  let address ← listener.getSockName
  let stop ← IO.Promise.new
  let server ← Async.toIO do
    let socket ← listener.accept
    discard <| socket.recv? 16384
    discard <| Async.ofTask stop.result?
    -- Keep the exact native socket owner live while deliberately not replying.
    discard <| socket.getSockName
  let client ← HttpLean.Transport.create { client := { timeoutMs := 40 } }
  let start ← IO.monoMsNow
  let result ← client.send { url := s!"http://127.0.0.1:{portOf address}/" }
  let elapsed := (← IO.monoMsNow) - start
  client.close
  stop.resolve ()
  (Async.ofAsyncTask server).block
  check (match result with | .error .timeout => true | _ => false) "stalled receive timeout"
  check (elapsed < 1000) "receive deadline must retire promptly"

private def tls (rootPath serverDer serverKey clientDer clientKey : String) : IO Unit := do
  let root ← IO.FS.readFile rootPath
  let serverCert ← IO.FS.readBinFile serverDer
  let serverKey ← IO.FS.readBinFile serverKey
  let clientCert ← IO.FS.readBinFile clientDer
  let clientKey ← IO.FS.readBinFile clientKey
  check (serverKey.size == 48 && clientKey.size == 48) "Ed25519 fixture PKCS8 size"
  let now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt
  let identity ← match _root_.Tls.Identity.create #[clientCert] (clientKey.extract 16 48) .clientAuth now true with
    | .ok identity => pure identity
    | .error error => throw (IO.userError error)
  let rejectedCrossOrigin ← try
    discard <| HttpLean.Transport.create {
      identity := some identity, client := { redirects := .stripCrossOrigin 1 }
    }
    pure false
  catch error => pure ((toString error).contains "cross-origin")
  check rejectedCrossOrigin "mTLS redirect identity privacy"
  let rejectedInsecure ← try
    discard <| Http2.Client.bootstrapTls (tlsConfig := {
      identity := some identity, insecureSkipVerification := true
    })
    pure false
  catch error => pure ((toString error).contains "identity requires authenticated peer")
  check rejectedInsecure "mTLS cannot disclose identity through insecure bootstrap"
  let trust ← match TLS13.X509.Chain.TrustStore.decodePEM root with
    | .ok trust => pure trust
    | .error error => throw (IO.userError error)
  let listener ← TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 8
  let address ← listener.getSockName
  let requests ← Std.Mutex.new 0
  let server ← Async.toIO do
    let socket ← listener.accept
    let entropy ← IO.getRandomBytes 64
    ContextAsync.run <| HttpLean.Transport.serveTlsConnection socket {
      serverRandom := entropy.extract 0 32
      x25519Private := entropy.extract 32 64
      certificateChain := #[serverCert]
      signingKey := serverKey.extract 16 48
      clientAuth := some { trustStore := trust, now }
    } (application requests)
  let client ← HttpLean.Transport.create { trustAnchorsPEM := some root, identity := some identity }
  let url := s!"https://127.0.0.1:{portOf address}/"
  try
    check ((← requireOk (← client.send { url })).body == "loopback".toUTF8) "mutually authenticated HTTPS GET"
    check ((← requireOk (← client.send { url })).body == "loopback".toUTF8) "HTTPS connection reuse"
  finally client.close
  (Async.ofAsyncTask server).block
  check ((← requests.atomically get) == 2) "HTTPS requests shared one accepted connection"

private def external (url rootPath : String) : IO Unit := do
  let root ← IO.FS.readFile rootPath
  let client ← HttpLean.Transport.create { trustAnchorsPEM := some root }
  try
    let response ← requireOk (← client.send { url, method := "PUT", body := "external".toUTF8 })
    check (response.status == 201 && response.body == "external".toUTF8) "Python/OpenSSL HTTPS PUT interop"
    let response ← requireOk (← client.send { url, method := "DELETE" })
    check (response.status == 204 && response.body.isEmpty) "Python/OpenSSL HTTPS DELETE reuse"
    let maximum := ByteArray.mk (Array.replicate (8 * 1024 * 1024) 42)
    let response ← requireOk (← client.send { url, method := "PUT", body := maximum })
    check (response.status == 201 && response.body == maximum) "maximum configured TLS body crosses bounded writer slices"
    let chunks ← IO.mkRef #["ex".toUTF8, "ternal".toUTF8]
    let received ← IO.mkRef ByteArray.empty
    let response ← requireOk (← client.upload { url, method := "PUT" } {
      length := 8
      next := chunks.modifyGet fun chunks => (chunks[0]?, chunks.extract 1 chunks.size)
    } (fun chunk => received.modify (· ++ chunk)))
    check (response.status == 201 && (← received.get) == "external".toUTF8) "Python/OpenSSL streamed HTTPS PUT"
  finally client.close

private def chunkDeadline : IO Unit := do
  let now ← IO.mkRef 100
  let written ← IO.mkRef (#[] : Array Nat)
  let bytes := ByteArray.mk (Array.replicate 32769 0)
  let result ← HttpLean.Transport.sendInChunks (fun chunk => do
    written.modify (·.push chunk.size)
    now.set 110) bytes 110 now.get
  check (match result with | .error .timeout => true | _ => false) "deadline expires between native slices"
  check ((← written.get) == #[16384]) "expired operation admits no second slice"
  written.set #[]
  discard <| requireOk (← HttpLean.Transport.sendInChunks
    (fun chunk => written.modify (·.push chunk.size)) bytes 111 now.get)
  check ((← written.get) == #[16384, 16384, 1]) "native slices bounded with exact remainder"

def main (args : List String) : IO Unit := do
  chunkDeadline
  match args with
  | ["external", url, root] => external url root
  | [root, serverDer, serverKey, clientDer, clientKey] =>
      plain
      deadline
      tls root serverDer serverKey clientDer clientKey
      IO.println "HTTP native loopback, deadline, and mutual TLS passed"
  | _ => throw (IO.userError "expected TLS fixture paths or external URL and root")
