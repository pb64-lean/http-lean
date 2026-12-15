import HttpLean.Transport

open HttpLean Std Std.Async

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def within (selector : Selector α) (what : String) (timeoutMs : Nat := 3000) : Async α := do
  Selectable.one #[
    .case selector pure,
    .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat timeoutMs)) fun _ =>
      throw (IO.userError s!"timed out waiting for {what}")
  ]

private def waitForTask (task : Task α) (what : String) (timeoutMs : Nat := 2000) : IO α := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) >= deadline then throw (IO.userError s!"timed out waiting for {what}")
    IO.sleep 1
  pure task.get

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

private def deadline (root : Option String) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 1
  let address ← listener.getSockName
  let stop ← Std.CancellationToken.new
  let server ← Async.toIO do
    let socket ← within listener.acceptSelector "stalled peer accept"
    let some bytes ← within (socket.recvSelector 16384) "stalled peer input"
      | throw (IO.userError "client closed before sending any bytes")
    check (!bytes.isEmpty && (root.isNone || bytes[0]? == some 22)) "expected request or TLS ClientHello"
    -- Keep the peer open without replying, but break the wait if the
    -- client's own deadline mechanism fails.
    try within stop.selector "stalled peer release" 2000
    finally try socket.shutdown catch _ => pure ()
  let scheme := if root.isSome then "https" else "http"
  let timeoutMs := if root.isSome then 400 else 100
  let client ← HttpLean.Transport.create { client := { timeoutMs }, trustAnchorsPEM := root }
  let start ← IO.monoMsNow
  let (result, elapsed) ← try
    let result ← client.send { url := s!"{scheme}://127.0.0.1:{portOf address}/" }
    pure (result, (← IO.monoMsNow) - start)
  finally
    discard <| Http2.CancellationToken.cancel stop
    client.close
    (Async.ofAsyncTask server).block
  check (match result with | .error .timeout => true | _ => false) s!"{scheme} stalled receive timeout"
  check (elapsed >= timeoutMs / 2 && elapsed < 1000) s!"{scheme} receive deadline must retire promptly"

private def tlsUrl (address : Std.Net.SocketAddress) : String :=
  s!"https://127.0.0.1:{portOf address}/"

private def tlsClient (root : String) (address : Std.Net.SocketAddress) : IO Http2.Client.TlsBootstrap :=
  Http2.Client.bootstrapTls { address } {
    trustAnchorsPEM := some root, verificationName := some "127.0.0.1", alpnProtocols := #["http/1.1"]
  }

private def startTlsPeer (serve : TCP.Socket.Client → Async Unit) (count : Nat := 1) :
    IO (Std.Net.SocketAddress × AsyncTask Unit) := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (loopback 0)
  listener.listen 1
  let address ← listener.getSockName
  let server ← Async.toIO do
    for _ in [0:count] do
      let socket ← within listener.acceptSelector "TLS peer accept"
      try serve socket
      catch error =>
        try socket.shutdown catch _ => pure ()
        throw error
  return (address, server)

private def expectPeerError (server : AsyncTask Unit) (expected : _root_.Tls.Server.Error) : IO Unit := do
  let .error error ← waitForTask server "TLS peer rejection"
    | throw (IO.userError s!"expected {expected}, connection accepted")
  let reason := toString error
  check (reason.contains (toString expected)) s!"expected {expected}, got {reason}"

private def expectTlsRejection (config : HttpLean.Transport.Config)
    (serve : TCP.Socket.Client → Async Unit) (expected : _root_.Tls.Server.Error) : IO Unit := do
  let (address, server) ← startTlsPeer serve
  let client ← HttpLean.Transport.create config
  -- A client may finish its flight before the server rejects an empty
  -- Certificate. Check the request result and the peer's actual TLS error.
  let result ← try client.send { url := tlsUrl address } finally client.close
  expectPeerError server expected
  check (match result with | .error .protocol | .error .transport => true | _ => false)
    "HTTPS request must fail on TLS rejection"

private def lastResponse := "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nlast".toUTF8

private def awaitClientClose (socket : TCP.Socket.Client) : Async Unit := do
  while (← within (socket.recvSelector 16384) "TLS client shutdown").isSome do pure ()

/-- A valid-looking response or a bare close_notify accompanying Finished must
prevent adoption before any HTTP request is sent. -/
private def unsolicited (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config)
    (earlyClose : Bool) : Async Unit := do
  let mut state := _root_.Tls.Server.start { tls with alpnProtocols := [] }
  repeat
    let some bytes ← within (socket.recvSelector 16384) "ClientHello"
      | throw (IO.userError "missing ClientHello")
    let output ← IO.ofExcept (_root_.Tls.Server.feed state bytes)
    state := output.state
    if state.phase == .waitingClientFinished then
      check (state.groupSelected == some .x25519mlkem768) "missing hybrid TLS negotiation"
      check state.peerServerName.isNone "IP literal sent as SNI"
      let some keys := state.writeKeys? | throw (IO.userError "missing application keys")
      let (_, extra) ← if earlyClose then IO.ofExcept (_root_.Tls.Record.«seal» keys .alert ⟨#[1, 0]⟩)
        else IO.ofExcept (_root_.Tls.Record.«seal» keys .applicationData lastResponse)
      socket.send (output.wireBytes ++ extra)
      break
    unless output.wireBytes.isEmpty do socket.send output.wireBytes
  awaitClientClose socket

private def loopbackGet (address : Std.Net.SocketAddress) : IO ByteArray := do
  let url := tlsUrl address
  let .ok uri := Url.parseInitial url | throw (IO.userError "bad loopback URI")
  requireOk (Protocol.renderRequest {} { url } uri)

private def receiveGet (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config) :
    Async _root_.Tls.Server.State := do
  let expected ← loopbackGet (← socket.getSockName)
  let (state, initial) ← Http2.Tls.serverHandshake socket tls
  let mut state := state
  let mut request := initial
  while request.size < expected.size do
    let some bytes ← within (socket.recvSelector 16384) "TLS request"
      | throw (IO.userError "missing TLS request")
    let output ← IO.ofExcept (_root_.Tls.Server.feed state bytes)
    state := output.state
    request := request ++ output.plaintext
    unless output.wireBytes.isEmpty do socket.send output.wireBytes
  check (request == expected) "expected one GET before TLS response"
  pure state

/-- Keep TCP open after the coalesced response and alert, so the client
must act on the authenticated close without waiting for a FIN. -/
private def replyAndClose (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config)
    (clean : Bool) : Async Unit := do
  let state ← receiveGet socket { tls with alpnProtocols := [] }
  let reply ← IO.ofExcept (_root_.Tls.Server.sealApplication state lastResponse)
  if clean then
    let alert ← IO.ofExcept (_root_.Tls.Server.closeNotify reply.state)
    socket.send (reply.wireBytes ++ alert.wireBytes)
  else
    socket.send reply.wireBytes
    socket.shutdown
  awaitClientClose socket

private def tlsClosure (root : String) (serverConfig : IO _root_.Tls.Server.Config) : IO Unit := do
  let config : HttpLean.Transport.Config := { trustAnchorsPEM := some root, client := { timeoutMs := 3000 } }
  for earlyClose in [true, false] do
    let (address, server) ← startTlsPeer fun socket => do
      unsolicited socket (← serverConfig) earlyClose
    let .ok uri := Url.parseInitial (tlsUrl address) | throw (IO.userError "bad loopback URI")
    let result ← HttpLean.Transport.connector config uri ((← IO.monoMsNow) + 3000)
    if let .ok conn := result then conn.close
    (Async.ofAsyncTask server).block
    check (match result with | .error .protocol => true | _ => false)
      "adopted unsolicited HTTP response or early TLS close"

  -- The response is independently reusable at the HTTP layer. Both requests
  -- can complete only if the managed pool establishes a second TLS connection.
  let (address, server) ← startTlsPeer (count := 2) fun socket => do
    replyAndClose socket (← serverConfig) true
  let client ← HttpLean.Transport.create config
  try
    for _ in [0:2] do
      let response ← requireOk (← client.send { url := tlsUrl address })
      check (response.body == "last".toUTF8) "lost response on TLS pool retirement"
  finally
    client.close
    (Async.ofAsyncTask server).block

  for clean in [true, false] do
    let (address, server) ← startTlsPeer fun socket => do
      replyAndClose socket (← serverConfig) clean
    try
      let .ok uri := Url.parseInitial (tlsUrl address) | throw (IO.userError "bad loopback URI")
      let deadline := (← IO.monoMsNow) + 3000
      let conn ← requireOk (← HttpLean.Transport.connector config uri deadline)
      try
        requireOk (← conn.send (← loopbackGet address) deadline)
        check ((← requireOk (← conn.recv deadline)) == some lastResponse) "lost final TLS plaintext"
        let eof ← conn.recv deadline
        if clean then
          check (← requireOk eof).isNone "expected authenticated EOF without TCP FIN"
        else
          check (match eof with | .error .protocol => true | _ => false) "accepted truncated TLS"
        check (!(← conn.canReuse)) "closed TLS connection eligible for pooling"
      finally conn.close
    finally (Async.ofAsyncTask server).block

  -- A damaged record after the handshake is a protocol fault, even if the
  -- socket is still open and the TLS writer can send an alert.
  let (address, server) ← startTlsPeer fun socket => do
    let state ← receiveGet socket (← serverConfig)
    let out ← IO.ofExcept (_root_.Tls.Server.sealApplication state "bad".toUTF8)
    let i := out.wireBytes.size - 1
    socket.send (out.wireBytes.set! i (out.wireBytes[i]! ^^^ 1))
    awaitClientClose socket
  let client ← HttpLean.Transport.create config
  let response ← try client.send { url := tlsUrl address } finally client.close
  (Async.ofAsyncTask server).block
  check (match response with | .error .protocol => true | _ => false) "expected TLS authentication failure"

private def serverShutdown (root : String) (serverConfig : IO _root_.Tls.Server.Config) : IO Unit := do
  let requests ← Std.Mutex.new 0
  let (address, server) ← startTlsPeer fun socket => do
    ContextAsync.run <| HttpLean.Transport.serveTlsConnection socket (← serverConfig)
      (application requests) (handshakeTimeoutMs := 0)
  let silent ← TCP.Socket.Client.mk
  (silent.connect address).block
  let timedOut ← try
    (Async.ofAsyncTask server).block
    pure false
  catch error => pure ((toString error).contains "TLS handshake timed out")
  check timedOut "expired server handshake allowed a socket read"
  let (address, server) ← startTlsPeer fun socket => do
    ContextAsync.run <| HttpLean.Transport.serveTlsConnection socket (← serverConfig) (application requests)
  let client ← tlsClient root address
  try
    client.session.abort
    client.session.socket.shutdown.block
    expectPeerError server .unexpectedEOF
    check ((← requests.atomically get) == 0) "truncated client reached the HTTP handler"
  finally client.close.block

  -- Hold the first handler until the next request fills the one-slot queue
  -- and a second slice of the same TLS record is waiting to enter it.
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let blocked ← IO.Promise.new
  let maximumRecvSize := 128
  let gated : HttpLean.Server.Application := {
    handle := fun incoming => do
      entered.resolve ()
      discard <| Async.ofTask release.result?
      (application requests).handle incoming
  }
  let (address, server) ← startTlsPeer fun socket => do
    ContextAsync.run <| HttpLean.Transport.TestSupport.serveTlsConnection socket (← serverConfig)
      gated { maxRequests := 1, maximumRecvSize } { blockedRead := some blocked }
  let client ← tlsClient root address
  try
    (client.session.sendAcknowledged "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8).block
    check (← waitForTask entered.result? "first handler").isSome "first handler never started"
    let next := "POST /bytes HTTP/1.1\r\nHost: localhost\r\nContent-Length: 4096\r\n\r\n"
    let bytes := next.toUTF8 ++ ByteArray.mk (Array.replicate 4096 42)
    (client.session.sendAcknowledged bytes).block
    check ((← waitForTask blocked.result? "blocked TLS reader") == some maximumRecvSize)
      "TLS reader exceeded maximumRecvSize"
    release.resolve ()
    IO.ofExcept (← waitForTask server "blocked TLS reader shutdown")
    check ((← requests.atomically get) == 1) "server exceeded its request limit"
  finally
    release.resolve ()
    client.close.block

private def truncatedRequest (root : String) (serverConfig : IO _root_.Tls.Server.Config)
    (badMac : Bool) : IO Unit := do
  let parent ← Std.CancellationContext.new
  let started ← IO.Promise.new
  let finished ← IO.Promise.new
  let app : HttpLean.Server.Application := {
    handle := fun incoming => do
      started.resolve incoming.body
      let response ← match ← HttpLean.Server.jsonBody (α := Nat) incoming with
        | .ok number => pure (HttpLean.Server.json 200 number)
        | .error response => pure response
      finished.resolve (response.status, ← ContextAsync.isCancelled)
      pure response
  }
  let (address, server) ← startTlsPeer fun socket => do
    ContextAsync.runIn parent <| HttpLean.Transport.serveTlsConnection socket (← serverConfig) app
  let client ← tlsClient root address
  try
    -- The first two bytes are already valid JSON. Wait until the handler has
    -- consumed both and is waiting for the third before failing the transport.
    let request := "POST /json HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: 3\r\n\r\n41"
    (client.session.sendAcknowledged request.toUTF8).block
    let some body ← waitForTask started.result? "handler dispatch"
      | throw (IO.userError "handler never started")
    let deadline := (← IO.monoMsNow) + 2000
    while (← body.getKnownSize.block) != some (.fixed 1) || !(← body.hasInterest.block) do
      if (← IO.monoMsNow) >= deadline then throw (IO.userError "JSON prefix never consumed")
      IO.sleep 1
    if badMac then
      let record ← IO.ofExcept (_root_.Tls.Client.sealApplication
        (← client.session.state.atomically get) "2".toUTF8)
      client.session.state.atomically (set record.state)
      let i := record.wireBytes.size - 1
      (client.session.socket.send (record.wireBytes.set! i (record.wireBytes[i]! ^^^ 1))).block
    else
      client.session.abort
      client.session.socket.shutdown.block
    check ((← waitForTask finished.result? "handler cancellation") == some (408, true))
      "truncated HTTPS request accepted as a complete JSON body"
    expectPeerError server (if badMac then .recordLayer .authenticationFailed else .unexpectedEOF)
    check (!(← parent.isCancelled)) "one TLS fault cancelled the caller"
  finally client.close.block

private def failedWriter (root : String) (serverConfig : IO _root_.Tls.Server.Config) : IO Unit := do
  let parent ← Std.CancellationContext.new
  let ready ← IO.Promise.new
  let cancelled ← IO.Promise.new
  let (address, server) ← startTlsPeer fun socket => do
    let app : HttpLean.Server.Application := {
      handle := fun _ => do
        -- Make the asynchronous KeyUpdate reply fail while Std.Http is
        -- waiting for the handler and has no socket selector registered.
        socket.shutdown
        ready.resolve ()
        ContextAsync.awaitCancellation
        cancelled.resolve ()
        pure (HttpLean.Server.text 408 "cancelled")
    }
    ContextAsync.runIn parent <| HttpLean.Transport.serveTlsConnection socket (← serverConfig) app
  let client ← tlsClient root address
  try
    (client.session.sendAcknowledged (← loopbackGet address)).block
    check (← waitForTask ready.result? "server write shutdown").isSome "handler never started"
    let update ← IO.ofExcept (_root_.Tls.Client.requestKeyUpdate (← client.session.state.atomically get) true)
    client.session.state.atomically (set update.state)
    (client.session.socket.send update.wireBytes).block
    check (← waitForTask cancelled.result? "writer failure cancellation").isSome "handler not cancelled"
    IO.ofExcept (← waitForTask server "failed writer shutdown")
    check (!(← parent.isCancelled)) "TLS writer cancelled the caller"
  finally client.close.block

private def cancelledHandshake (serverConfig : IO _root_.Tls.Server.Config) : IO Unit := do
  let parent ← Std.CancellationContext.new
  let (address, server) ← startTlsPeer fun socket => do
    ContextAsync.runIn parent <| HttpLean.Transport.serveTlsConnection socket (← serverConfig)
      (application (← Std.Mutex.new 0)) (handshakeTimeoutMs := 30000)
  let socket ← TCP.Socket.Client.mk
  (socket.connect address).block
  try
    -- Receipt of the server flight proves the handshake is underway. Withhold
    -- client Finished and keep the socket open through cancellation.
    let hello ← IO.ofExcept (_root_.Tls.Client.start {
      clientRandom := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      alpnProtocols := #["http/1.1"]
    })
    (socket.send hello.wireBytes).block
    check ((← (within (socket.recvSelector 1) "ServerHello").block) == some ⟨#[22]⟩)
      "server never entered TLS handshake"
    parent.cancel .shutdown
    let .error error ← waitForTask server "cancelled TLS handshake"
      | throw (IO.userError "cancelled handshake succeeded")
    check ((toString error).contains "cancelled") s!"unexpected handshake error {error}"
  finally try socket.shutdown.block catch _ => pure ()

private def cancelledWrite (root : String) (serverConfig : IO _root_.Tls.Server.Config) : IO Unit := do
  let parent ← Std.CancellationContext.new
  let lastWrite ← IO.mkRef none
  -- The client leaves the entire response unread. Wait for a single
  -- acknowledgement to stay pending as the socket buffers fill.
  let block := ByteArray.mk (Array.replicate 16384 42)
  let body := (List.range 1024).foldl (fun bytes _ => bytes ++ block) ByteArray.empty
  let app : HttpLean.Server.Application := { handle := fun _ => pure { status := 200, body } }
  let (address, server) ← startTlsPeer fun socket => do
    ContextAsync.runIn parent <| HttpLean.Transport.TestSupport.serveTlsConnection socket
      (← serverConfig) app { maxRequests := 1 } { lastWrite := some lastWrite }
  let client ← tlsClient root address
  try
    (client.session.sendAcknowledged (← loopbackGet address)).block
    let deadline := (← IO.monoMsNow) + 3000
    repeat
      check (!(← IO.hasFinished server)) "large TLS response finished without a reader"
      check ((← IO.monoMsNow) < deadline) "TLS write never stalled"
      if let some task ← lastWrite.get then
        IO.sleep 50
        unless ← IO.hasFinished task do
          parent.cancel .shutdown
          check (!(← waitForTask task "aborted TLS write").isOk) "stalled write acknowledged on shutdown"
          break
      else IO.sleep 1
    IO.ofExcept (← waitForTask server "cancelled acknowledged TLS write")
  finally client.close.block

private def tls (rootPath serverDer serverKey clientDer clientKey : String) : IO Unit := do
  let root ← IO.FS.readFile rootPath
  deadline (some root)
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
  let serverConfig : IO _root_.Tls.Server.Config := do
    return {
      serverRandom := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      mlkemEntropy := some (← HaclStar.Random.sampleMLKEMCoins)
      certificateChain := #[serverCert]
      signingKey := .ed25519 (serverKey.extract 16 48)
      alpnProtocols := ["http/1.1"]
    }
  let requests ← Std.Mutex.new 0
  let serveMutual : TCP.Socket.Client → Async Unit := fun socket => do
    -- Force a HelloRetryRequest and AES-256-GCM. The stale policy time
    -- predates the client certificate and must be refreshed at admission.
    ContextAsync.run <| HttpLean.Transport.serveTlsConnection socket {
      (← serverConfig) with
      cipherSuites := [.aes256GcmSha384]
      retryCookie := some (← HaclStar.Random.bytes 16)
      clientAuth := some { trustStore := trust, now := 0 }
    } (application requests)
  let config : HttpLean.Transport.Config := { trustAnchorsPEM := some root, identity := some identity }
  let (address, server) ← startTlsPeer serveMutual
  let url := tlsUrl address
  let client ← HttpLean.Transport.create config
  try
    check ((← requireOk (← client.send { url })).body == "loopback".toUTF8) "mutually authenticated HTTPS GET"
    check ((← requireOk (← client.send { url })).body == "loopback".toUTF8) "HTTPS connection reuse"
  finally client.close
  (Async.ofAsyncTask server).block
  check ((← requests.atomically get) == 2) "HTTPS requests shared one accepted connection"
  expectTlsRejection { config with identity := none } serveMutual .clientCertificateRequired
  check ((← requests.atomically get) == 2) "anonymous client reached the mTLS application"
  expectTlsRejection config (fun socket => do
    let (session, _) ← Http2.Tls.ServerSession.establishWithLeftover socket
      { (← serverConfig) with alpnProtocols := ["h2"] }
    session.close) .noApplicationProtocol
  -- Only this test peer bypasses its local purpose check, to present a
  -- trusted client-only certificate with a matching IP SAN as a server.
  expectTlsRejection config (fun socket => do
    let (session, _) ← Http2.Tls.ServerSession.establishWithLeftover socket {
      (← serverConfig) with
      certificateChain := identity.certificateChain
      signingKey := identity.signingKey
      enforceLeafPurpose := false
      clientAuth := some { trustStore := trust, now }
    }
    session.close) (.peerAlert 2 42)
  tlsClosure root serverConfig
  serverShutdown root serverConfig
  truncatedRequest root serverConfig false
  truncatedRequest root serverConfig true
  failedWriter root serverConfig
  cancelledHandshake serverConfig
  cancelledWrite root serverConfig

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
  let fail := fun _ => do
    now.set 111
    throw (IO.userError "write failed")
  let expired ← HttpLean.Transport.sendInChunks fail bytes 111 now.get
  check (match expired with | .error .timeout => true | _ => false) "deadline expired during failed write"
  let timely ← HttpLean.Transport.sendInChunks fail bytes 112 now.get
  check (match timely with | .error .transport => true | _ => false) "timely write failure was not a transport error"

def main (args : List String) : IO Unit := do
  chunkDeadline
  match args with
  | ["external", url, root] => external url root
  | [root, serverDer, serverKey, clientDer, clientKey] =>
      plain
      deadline none
      tls root serverDer serverKey clientDer clientKey
      IO.println "HTTP native loopback, deadline, and mutual TLS passed"
  | _ => throw (IO.userError "expected TLS fixture paths or external URL and root")
