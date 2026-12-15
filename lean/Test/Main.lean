import HttpLean
import Test.Primitives

open HttpLean
open Std.Async

private def Except.isError (result : Except ε α) : Bool := !result.isOk

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def ok [Repr ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (reprStr error))

private def wire (status : Nat) (body : String) (headers : String := "") : ByteArray :=
  s!"HTTP/1.1 {status} Response\r\nContent-Length: {body.toUTF8.size}\r\n{headers}\r\n{body}".toUTF8

private def decode (chunks : Array ByteArray) (maximum : Nat := 100)
    (method : String := "GET") : Except Error (Response × Bool) := do
  let mut decoder := Protocol.Decoder.create {} method maximum
  let mut body := ByteArray.empty
  for chunk in chunks do
    decoder ← decoder.feed chunk
    let (chunks, next) := decoder.takeChunks
    decoder := next
    for chunk in chunks do body := body ++ chunk
  match ← decoder.completed? with
  | some (response, reuse) => pure ({ response with body }, reuse)
  | none =>
      decoder ← decoder.finish
      let (chunks, next) := decoder.takeChunks
      decoder := next
      for chunk in chunks do body := body ++ chunk
      let some (response, reuse) ← decoder.completed? | throw .protocol
      pure ({ response with body }, reuse)

private def protocolTests : IO Unit := do
  let response ← ok <| decode #[wire 200 "hello"]
  check (response.1.body == "hello".toUTF8 && response.2) "fixed response/reuse"
  let fragmented := (wire 200 "binary").data.map fun byte => ByteArray.mk #[byte]
  check ((← ok (decode fragmented)).1.body == "binary".toUTF8) "fragmented response"
  check ((decode #[wire 200 "abcdef"] 5).isError) "declared body overflow"
  let chunked := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\n\r\n".toUTF8
  check ((← ok (decode #[chunked] 5)).1.body == "abcde".toUTF8) "chunked response"
  check ((decode #[chunked] 4).isError) "chunked overflow"
  check ((decode #["HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nab".toUTF8]).isError) "truncated framing"
  check ((decode #[wire 200 "x" ++ wire 200 "y"]).isError) "unsolicited trailing response"
  check ((decode #["HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n".toUTF8]).isError) "ambiguous framing"
  check ((← ok (decode #["HTTP/1.1 103 Early Hints\r\n\r\n".toUTF8 ++ wire 200 "x"])).1.status == 200) "informational response"
  check ((← ok (decode #["HTTP/1.1 204 No Content\r\n\r\n".toUTF8] 0)).1.body.isEmpty) "empty response budget"
  check ((← ok (decode #["HTTP/1.1 200 OK\r\nContent-Length: 99999\r\n\r\n".toUTF8] 0 "HEAD")).1.body.isEmpty) "HEAD representation length"
  let lengthlessHead ← ok (decode #["HTTP/1.1 200 OK\r\n\r\n".toUTF8] 0 "HEAD")
  check (lengthlessHead.1.body.isEmpty && lengthlessHead.2) "HEAD without Content-Length permits reuse"
  check ((decode #[wire 200 "x"] 1 "HEAD").isError) "unsolicited bytes after HEAD"
  check (!(← ok (decode #["HTTP/1.1 200 OK\r\n\r\nclosing".toUTF8])).2) "EOF response not reusable"
  let uri ← ok <| Url.parseInitial "https://example.com/a%2Fb?x=+&x=%20"
  check (uri.requestTarget == "/a%2Fb?x=+&x=%20") "raw URI preservation"
  check ((Url.parseInitial "https://user:pass@example.com/").isError) "userinfo denied"
  check ((Url.resolveLocation uri "http://example.com/").isError) "TLS downgrade denied"
  check ((← ok (Url.resolveLocation uri "../next?")).requestTarget == "/next?") "relative redirect raw empty query"
  check ((Protocol.renderRequest {} { url := uri.absoluteUri, method := "PUT", body := "body".toUTF8 } uri).isOk) "generic method"
  check ((Protocol.renderRequest {} { url := uri.absoluteUri, headers := #[("X", "a\r\nb")] } uri).isError) "header injection"
  check ((Protocol.renderRequest {} { url := uri.absoluteUri, headers := #[("Content-Length", "5")] } uri).isError) "caller framing denied"

private def redirectTests : IO Unit := do
  let current ← ok <| Url.parseInitial "https://a.test/start"
  let headers := #[("Authorization", "secret"), ("X-Custom-Credential", "secret"),
    ("Content-Type", "application/json")]
  for status in #[301, 302, 303, 307, 308] do
    for method in #["GET", "HEAD", "POST", "PUT", "DELETE"] do
      for body in #[ByteArray.empty, "payload".toUTF8] do
        let request : Request := { url := current.absoluteUri, method, headers, body }
        let response : Response := { status, headers := #[("LoCaTiOn", "https://b.test/next")] }
        let result := Client.redirectRequest (.stripCrossOrigin 2) request current response
        let rewritten := status == 303 && method != "HEAD"
        let permitted := rewritten || ((method == "GET" || method == "HEAD") && body.isEmpty)
        check (result.isOk == permitted) "cross-origin redirect admission matrix"
        if let .ok next := result then
          check (next.headers.isEmpty && next.body.isEmpty) "cross-origin payload isolation"
          check (next.method == (if rewritten then "GET" else method)) "redirect method selection"
        check ((Client.redirectRequest (.sameOrigin 2) request current response).isError)
          "same-origin policy rejects foreign destination"
  let request : Request := { url := current.absoluteUri, headers }
  let response : Response := { status := 302, headers := #[("location", "https://a.test:443/next")] }
  let next ← ok <| Client.redirectRequest (.sameOrigin 2) request current response
  check (next.headers == headers) "equivalent default port preserves same-origin headers"
  check ((Client.redirectRequest .disabled request current response).isError) "disabled redirects"
  let ambiguous := { response with headers := response.headers.push ("LOCATION", "/other") }
  check ((Client.redirectRequest (.sameOrigin 2) request current ambiguous).isError)
    "duplicate Location fields denied"

private structure Fake where
  connector : Connector
  opened : IO.Ref Nat
  closed : IO.Ref Nat
  sent : IO.Ref (Array ByteArray)

private def fake (responses : Array ByteArray) (canReuse : Bool := true) : IO Fake := do
  let opened ← IO.mkRef 0
  let closed ← IO.mkRef 0
  let sent ← IO.mkRef #[]
  let next ← IO.mkRef 0
  pure { opened, closed, sent, connector := fun _ _ => do
    opened.modify (· + 1)
    let pending ← IO.mkRef (none : Option ByteArray)
    pure (.ok {
      send := fun bytes _ => do
        sent.modify (·.push bytes)
        let index ← next.modifyGet fun index => (index, index + 1)
        pending.set responses[index]?
        pure (.ok ())
      recv := fun _ => do pure (.ok (← pending.modifyGet fun bytes => (bytes, none)))
      close := closed.modify (· + 1)
      canReuse := pure canReuse
    }) }

private def clientTests : IO Unit := do
  let peer ← fake #[wire 200 "one", wire 200 "two"]
  let client ← Client.createWith peer.connector
  check ((← ok (← client.send { url := "https://a.test/" })).body == "one".toUTF8) "first response"
  check ((← ok (← client.send { url := "https://a.test/" })).body == "two".toUTF8) "second response"
  check ((← peer.opened.get) == 1) "connection reuse"
  client.close
  client.close
  check ((← peer.closed.get) == 1) "exact idempotent close"
  check ((← client.send { url := "https://a.test/" }).isError) "closed admission"
  let peer ← fake #[wire 200 "last", wire 200 "fresh"] (canReuse := false)
  let client ← Client.createWith peer.connector
  for body in ["last", "fresh"] do
    let response ← ok (← client.send { url := "https://a.test/" })
    check (response.body == body.toUTF8) "transport close preserves complete response"
  check ((← peer.opened.get) == 2 && (← peer.closed.get) == 2 && (← peer.sent.get).size == 2)
    "known closed connections must retire before another request"
  client.close
  let live ← IO.mkRef true
  let peer ← fake #[wire 200 "first", wire 200 "fresh"]
  let client ← Client.createWith (fun url deadline => do
    let connection ← ok (← peer.connector url deadline)
    if (← peer.opened.get) == 1 then return .ok { connection with canReuse := live.get }
    check ((← peer.closed.get) == 1 && (← peer.sent.get).size == 1)
      "idle failure retired before opening replacement"
    -- The original three-argument constructor still defaults to reusable.
    return .ok (Connection.mk connection.send connection.recv connection.close))
    { maximumConnections := 1 }
  let request : Request := { url := "https://a.test/" }
  discard <| ok (← client.send request)
  check ((← peer.closed.get) == 0) "live connection enters idle pool"
  live.set false
  check ((← ok (← client.send request)).body == "fresh".toUTF8) "fresh response after idle failure"
  check ((← peer.opened.get) == 2 && (← peer.closed.get) == 1 && (← peer.sent.get).size == 2)
    "checkout evicts failed idle connection before sending"
  client.close
  check ((← peer.closed.get) == 2) "each connection closed once after idle failure"
  let peer ← fake #[wire 302 "redirect" "Location: https://b.test/next\r\n", wire 200 "final"]
  let client ← Client.createWith peer.connector { redirects := .stripCrossOrigin 2 }
  check ((← ok (← client.send { url := "https://a.test/", headers := #[("Authorization", "secret"), ("X-Api-Key", "other-secret")] })).body == "final".toUTF8) "redirect collection excludes intermediate body"
  let sent ← peer.sent.get
  let second := String.fromUTF8! sent[1]!
  check (!(second.contains "secret") && !(second.contains "Authorization")) "all cross-origin caller headers stripped"
  client.close
  let peer ← fake #[wire 302 "four" "Location: /next\r\n", wire 200 "four"]
  let client ← Client.createWith peer.connector { redirects := .sameOrigin 1, maximumResponseBytes := 7 }
  check ((← client.send { url := "https://a.test/" }).isError) "cumulative redirect body limit"
  client.close
  let peer ← fake #[wire 302 "" "Location: /next\r\n"]
  let client ← Client.createWith peer.connector { redirects := .sameOrigin 1 }
  check ((← client.send { url := "https://a.test/", method := "POST" }).isError) "unsafe redirect replay denied"
  check ((← peer.sent.get).size == 1) "unsafe method sent once"
  client.close
  let peer ← fake #[wire 200 "body"]
  let client ← Client.createWith peer.connector
  check ((← client.stream { url := "http://a.test/" } fun _ => throw (IO.userError "sink")).isError) "sink failure surfaced"
  check ((← peer.closed.get) == 1) "sink failure retires connection"
  client.close
  let started ← IO.Promise.new
  let gate ← IO.Promise.new
  let closes ← Std.Mutex.new 0
  let client ← Client.createWith (fun _ _ => pure (.ok {
    send := fun _ _ => pure (.ok ())
    recv := fun _ => do
      started.resolve ()
      discard <| IO.wait gate.result?
      pure (.ok (some (wire 200 "owned")))
    close := closes.atomically do modify (· + 1)
  })) { maximumConnections := 1 }
  let running ← IO.asTask (client.send { url := "http://a.test/" })
  discard <| IO.wait started.result?
  check ((← client.send { url := "http://a.test/" }).isError) "bounded concurrent admission"
  let closing ← IO.asTask client.close
  IO.sleep 10
  check (!(← IO.hasFinished closing)) "close must await active owner"
  gate.resolve ()
  match ← IO.wait running with
  | .error error => throw error
  | .ok result => discard <| ok result
  match ← IO.wait closing with
  | .error error => throw error
  | .ok () => pure ()
  check ((← closes.atomically get) == 1) "active connection closed once"

private def request (path : Array String := #[]) (method : String := "GET")
    (body : String := "") (contentType : String := "application/json") : IO Server.Incoming := do
  pure {
    method, path, target := "/"
    headers := #[("content-type", contentType)]
    body := ← (Std.Http.Body.fromBytes body.toUTF8).block
  }

private def uploadTests : IO Unit := do
  let sent ← IO.mkRef (#[] : Array ByteArray)
  let closed ← IO.mkRef 0
  let peer : Connector := fun _ _ => pure (.ok {
    send := fun bytes _ => do sent.modify (·.push bytes); pure (.ok ())
    recv := fun _ => pure (.ok (some (wire 200 "result")))
    close := closed.modify (· + 1)
  })
  let client ← Client.createWith peer
  let chunks ← IO.mkRef #["ab".toUTF8, "c".toUTF8]
  let body : UploadBody := {
    length := 3
    next := chunks.modifyGet fun chunks => (chunks[0]?, chunks.extract 1 chunks.size)
  }
  let received ← IO.mkRef ByteArray.empty
  let response ← ok (← client.upload { url := "http://a.test/", method := "PUT" } body
    (fun chunk => received.modify (· ++ chunk)))
  check (response.status == 200 && (← received.get) == "result".toUTF8) "streamed upload response"
  let writes ← sent.get
  check (writes.size == 3 && writes[1]! == "ab".toUTF8 && writes[2]! == "c".toUTF8) "upload chunk backpressure"
  check ((String.fromUTF8! writes[0]!).contains "Content-Length: 3") "stream upload framing"
  check ((← client.upload { url := "http://a.test/" } { length := 1, next := pure none }
    (fun _ => pure ())).isError) "short upload rejected"
  check ((← closed.get) == 1) "short upload retires reused connection"
  check ((← client.upload { url := "http://a.test/" } { length := 1, next := pure (some "ab".toUTF8) }
    (fun _ => pure ())).isError) "long upload rejected before sending chunk"
  check ((← client.upload { url := "http://a.test/" } { length := 1, next := pure (some ByteArray.empty) }
    (fun _ => pure ())).isError) "empty upload chunk rejected"
  check ((← client.upload { url := "http://a.test/" } { length := 1, next := throw (IO.userError "producer-secret") }
    (fun _ => pure ())).isError) "producer failure redacted"
  client.close

private def serverTests : IO Unit := do
  let router : Server.Router := { routes := #[
    Server.route "GET" Server.Path.root (fun _ _ => pure (Server.text 200 "ready")),
    Server.route "GET" ((Server.Path.literal "items").append Server.Path.nat)
      (fun (_, id) _ => pure (Server.text 200 (toString id)))
  ] }
  let run := fun incoming => (ContextAsync.run (router.handle incoming)).block
  check ((← run (← request)).body == "ready".toUTF8) "root route"
  check ((← run (← request #["items", "42"])).body == "42".toUTF8) "typed nat route"
  check ((← run (← request #["items", "bad"])).status == 404) "typed path rejection"
  check ((← run (← request #["items", "42", "extra"])).status == 404) "no prefix route matches"
  check ((← run (← request #[] "POST")).status == 405) "method boundary"
  let parse := fun incoming maximum => (ContextAsync.run (Server.jsonBody (α := Nat) incoming maximum)).block
  check ((← parse (← request #[] "POST" "42") 20).isOk) "typed JSON decoding"
  check ((← parse (← request #[] "POST" "\"string\"") 20).isError) "typed JSON schema validation"
  check ((← parse (← request #[] "POST" "{bad") 20).isError) "invalid JSON"
  check ((← parse (← request #[] "POST" "123") 2).isError) "JSON byte limit"
  check ((← parse (← request #[] "POST" "42" "text/plain") 20).isError) "JSON content type"
  let order ← IO.mkRef #[]
  let layer := fun (n : Nat) (next : Server.Handler) incoming => do
    order.modify (·.push n)
    let result ← next incoming
    order.modify (·.push (n + 10))
    pure result
  discard <| (ContextAsync.run ((Server.middleware #[layer 1, layer 2] router.handle) (← request))).block
  check ((← order.get) == #[1, 2, 12, 11]) "middleware nesting order"
  let failed : Server.Handler := fun _ => throw (IO.userError "secret-error")
  check ((← (ContextAsync.run (Server.recover failed (← request))).block).body == "internal server error".toUTF8) "exception redaction"

private def absoluteDeadlineTests : IO Unit := do
  let connected ← IO.mkRef 0
  let deadlines ← IO.mkRef (#[] : Array Nat)
  let client ← Client.createWith (fun _ deadline => do
    connected.modify (· + 1)
    deadlines.modify (·.push deadline)
    pure (.ok {
      send := fun _ deadline => do
        deadlines.modify (·.push deadline)
        pure (.ok ())
      recv := fun deadline => do
        deadlines.modify (·.push deadline)
        pure (.ok (some (wire 200 "ok")))
      close := pure ()
    })) { timeoutMs := 20 } (pure 100)
  let request : Request := { url := "https://example.test/" }
  check (match ← client.sendBefore request 100 with | .error .timeout => true | _ => false) "expired absolute deadline"
  check ((← connected.get) == 0) "expired deadline does not open connector"
  check ((← ok (← client.sendBefore request 105)).body == "ok".toUTF8) "earlier caller deadline"
  check ((← deadlines.get) == #[105, 105, 105]) "caller deadline forwarded unchanged"
  deadlines.set #[]
  let body ← IO.mkRef ByteArray.empty
  discard <| ok (← client.streamBefore request 1000 (fun chunk => body.modify (· ++ chunk)))
  check ((← connected.get) == 1 && (← body.get) == "ok".toUTF8) "deadline APIs share managed pool"
  check ((← deadlines.get) == #[120, 120]) "later caller deadline capped by client timeout"
  client.close
  let now ← IO.mkRef 100
  let live ← IO.mkRef true
  let peer ← fake #[wire 200 "first"]
  let client ← Client.createWith (fun url deadline => do
    let connection ← ok (← peer.connector url deadline)
    return .ok { connection with canReuse := live.get, close := connection.close *> now.set 105 })
    {} now.get
  discard <| ok (← client.send request)
  live.set false
  check (match ← client.sendBefore request 105 with | .error .timeout => true | _ => false)
    "deadline elapsed retiring an idle connection"
  check ((← peer.opened.get) == 1 && (← peer.closed.get) == 1) "no replacement opened after deadline"
  client.close

def main : IO Unit := do
  HttpLean.Test.primitives
  protocolTests
  redirectTests
  clientTests
  uploadTests
  serverTests
  absoluteDeadlineTests
  IO.println "http-lean: protocol, client lifecycle, redirects, routing and JSON tests passed"
