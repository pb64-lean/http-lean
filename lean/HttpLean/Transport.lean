import HttpLean
import Http2.Client
import Http2.NameResolver
import Http2.TrustAnchors

namespace HttpLean.Transport

open Std Std.Async

structure Config where
  client : HttpLean.Config := {}
  /-- None loads the reviewed system trust bundle, never an insecure fallback. -/
  trustAnchorsPEM : Option String := none
  /-- Capture an IdentityStore snapshot once per client generation. -/
  identity : Option _root_.Tls.Identity := none

private def hostName (host : Std.Http.URI.Host) : String :=
  match host with
  | .name name => toString name
  | .ipv4 ip => toString ip
  | .ipv6 ip => toString ip

private def resolve (url : Url.Uri) (stop : Std.CancellationToken) :
    Async (Except HttpLean.Error (Array Http2.NameResolver.Address)) := do
  match url.host with
  | .ipv4 address => pure (.ok #[Http2.NameResolver.Address.ofIP (.v4 address) url.effectivePort])
  | .ipv6 address => pure (.ok #[Http2.NameResolver.Address.ofIP (.v6 address) url.effectivePort])
  | .name name =>
      pure <| (← Http2.NameResolver.resolveHostAsync (toString name) url.effectivePort (some stop))
        |>.mapError fun _ => HttpLean.Error.transport

/-- Timer ownership is retained and joined. DNS/connect remain cooperative at
the pinned native boundary; elapsed deadlines are checked before any new effect. -/
private def withDeadline (deadline : Nat) (action : Std.CancellationToken → Async α) : Async α := do
  let stop ← Std.CancellationToken.new
  let timerStop ← Std.CancellationToken.new
  let remaining := deadline - (← IO.monoMsNow)
  let timer ← Async.toIO do
    let timedOut ← Selectable.one #[
      .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat remaining)) fun _ => pure true,
      .case timerStop.selector fun _ => pure false
    ]
    if timedOut then discard <| Http2.CancellationToken.cancel stop .deadline
  try action stop
  finally
    discard <| Http2.CancellationToken.cancel timerStop .cancel
    Async.ofAsyncTask timer

private def receiveSocket (socket : TCP.Socket.Client) (deadline : Nat) :
    Async (Except HttpLean.Error (Option ByteArray)) := do
  let now ← IO.monoMsNow
  if now >= deadline then return .error .timeout
  try
    Selectable.one #[
      .case (socket.recvSelector 16384) fun bytes => pure (.ok bytes),
      .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat (deadline - now)))
        fun _ => pure (.error .timeout)
    ]
  catch _ => pure (.error .transport)

/-- Bounded native write seam. Each slice settles before another is admitted;
the original absolute deadline is checked before and after every owned write.
The injected clock/write are also useful for deterministic boundary tests. -/
def sendInChunks (write : ByteArray → IO Unit) (bytes : ByteArray) (deadline : Nat)
    (clock : IO Nat := IO.monoMsNow) : IO (Except Error Unit) := do
  if (← clock) >= deadline then return .error .timeout
  for index in [0:(bytes.size + 16383) / 16384] do
    if (← clock) >= deadline then return .error .timeout
    try write (bytes.extract (index * 16384) (min bytes.size ((index + 1) * 16384)))
    catch _ => return .error .transport
    if (← clock) >= deadline then return .error .timeout
  pure (.ok ())

private def plainConnection (socket : TCP.Socket.Client) : HttpLean.Connection := {
  send := fun bytes deadline => sendInChunks (fun chunk => (socket.send chunk).block) bytes deadline
  recv := fun deadline => (receiveSocket socket deadline).block
  -- No retained background task. Consuming this closure releases its sole
  -- source-level socket owner and lets the native external finalizer close it.
  close := pure ()
}

private partial def receiveTls (session : Http2.Tls.ClientSession) (deadline : Nat) :
    IO (Except HttpLean.Error (Option ByteArray)) := do
  match ← (receiveSocket session.socket deadline).block with
  | .error error => pure (.error error)
  | .ok none => pure (.error .protocol) -- unauthenticated TLS truncation
  | .ok (some bytes) =>
      try
        match ← session.feedInbound bytes with
        | none => pure (.ok none) -- authenticated close_notify
        | some plaintext =>
            if plaintext.isEmpty then receiveTls session deadline
            else pure (.ok (some plaintext))
      catch _ => pure (.error .transport)

private def tlsConnection (bootstrap : Http2.Client.TlsBootstrap) : IO HttpLean.Connection := do
  let initial ← IO.mkRef (if bootstrap.initialInbound.isEmpty then none else some bootstrap.initialInbound)
  pure {
    send := fun bytes deadline => sendInChunks
      (fun chunk => (bootstrap.session.sendAcknowledged chunk).block) bytes deadline
    recv := fun deadline => do
      match ← initial.modifyGet fun bytes => (bytes, none) with
      | some bytes => pure (.ok (some bytes))
      | none => receiveTls bootstrap.session deadline
    close := bootstrap.session.close.block
  }

def connector (config : Config) : Connector := fun url deadline => Async.block do
  withDeadline deadline fun stop => do
    let addresses ← match ← resolve url stop with
      | .error error => return .error error
      | .ok addresses => pure addresses
    if (← IO.monoMsNow) >= deadline then return .error .timeout
    let trust ← if !url.scheme.useTls then pure none else
      match config.trustAnchorsPEM with
      | some pem => pure (some pem)
      | none => match ← Http2.TrustAnchors.load with
        | .ok bundle => pure (some bundle.pem)
        | .error _ => return .error .transport
    for address in addresses do
      if (← IO.monoMsNow) >= deadline then return .error .timeout
      try
        if url.scheme.useTls then
          let bootstrap ← Http2.Client.bootstrapTlsAsync {
            address := address.socketAddress
            authority := url.authority
            scheme := "https"
          } {
            serverName := match url.host with | .name _ => some (hostName url.host) | _ => none
            verificationName := some (hostName url.host)
            trustAnchorsPEM := trust
            alpnProtocols := #["http/1.1"]
            identity := config.identity
          } (some stop)
          let selected ← bootstrap.session.alpnSelected
          if selected.isSome && selected != some "http/1.1" then
            bootstrap.close
            return .error .protocol
          return .ok (← tlsConnection bootstrap)
        else
          let socket ← TCP.Socket.Client.mk
          socket.connect address.socketAddress
          socket.noDelay
          return .ok (plainConnection socket)
      catch _ => pure ()
    if (← IO.monoMsNow) >= deadline then pure (.error .timeout) else pure (.error .transport)

/-- Managed HTTP/1.1 client using existing TLS/session/DNS implementations. -/
def create (config : Config := {}) : IO Client := do
  if config.identity.isSome then
    match config.client.redirects with
    | .stripCrossOrigin _ => throw (IO.userError "client identity forbids cross-origin redirects")
    | _ => pure ()
  Client.createWith (connector config) config.client

private structure ServerConnection where
  session : Http2.Tls.ServerSession
  inbound : Std.CloseableChannel ByteArray
  stop : Std.CancellationToken
  reader : AsyncTask Unit

private def closeServerConnection (connection : ServerConnection) : IO Unit := do
  discard <| Http2.CancellationToken.cancel connection.stop .cancel
  discard <| connection.inbound.close.toBaseIO
  try (Async.ofAsyncTask connection.reader).block catch _ => pure ()
  connection.session.close.block

instance : Std.Http.Transport ServerConnection where
  recv connection _ := do await (← connection.inbound.recv)
  recvSelector connection _ := connection.inbound.recvSelector
  sendAll connection chunks := do
    for chunk in chunks do
      for index in [0:(chunk.size + 16383) / 16384] do
        connection.session.sendAcknowledged
          (chunk.extract (index * 16384) (min chunk.size ((index + 1) * 16384)))
  close := closeServerConnection

private def serverConnection (session : Http2.Tls.ServerSession) (initial : ByteArray) :
    IO ServerConnection := do
  let inbound ← Std.CloseableChannel.new (some 1)
  let stop ← Std.CancellationToken.new
  let reader ← Async.toIO do
    try
      if !initial.isEmpty then
        discard <| Async.ofTask (← inbound.send initial)
      repeat
        let bytes? ← Selectable.one #[
          .case (session.socket.recvSelector 16384) pure,
          .case stop.selector fun _ => pure none
        ]
        let some bytes := bytes? | break
        let some plaintext ← session.feedInbound bytes | break
        unless plaintext.isEmpty do
          if !(← Async.ofTask (← inbound.send plaintext)).isOk then break
    finally discard <| inbound.close.toBaseIO
  pure { session, inbound, stop, reader }

/-- Adapt an accepted socket to the standard H1 server after a verified TLS
handshake. The caller owns listener/admission and supplies the application
cancellation context; no second HTTP parser or HTTP server loop is introduced. -/
def serveTlsConnection (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config)
    (application : Server.Application) (http : Std.Http.Config := {})
    (handshakeTimeoutMs : Nat := 10000) : ContextAsync Unit := do
  let (session, initial) ← withDeadline ((← IO.monoMsNow) + handshakeTimeoutMs) fun stop =>
    Http2.Tls.ServerSession.establishWithLeftover socket
      { tls with alpnProtocols := ["http/1.1"] } 16384 (some stop)
  let connection ← serverConnection session initial
  try Std.Http.Server.serveConnection connection application http
  finally closeServerConnection connection

end HttpLean.Transport
