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
private def withDeadline (deadline : Nat) (action : Std.CancellationToken → Async α)
    (parent : Option Std.CancellationToken := none) : Async α := do
  let stop ← Std.CancellationToken.new
  let timerStop ← Std.CancellationToken.new
  let remaining := deadline - (← IO.monoMsNow)
  let timer ← Async.toIO do
    let mut cases : Array (Selectable Unit) := #[
      .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat remaining)) fun _ =>
        discard <| Http2.CancellationToken.cancel stop .deadline,
      .case timerStop.selector fun _ => pure ()
    ]
    if let some token := parent then
      cases := cases.push (.case token.selector fun _ =>
        discard <| Http2.CancellationToken.cancel stop .cancel)
    Selectable.one cases
  try action stop
  finally
    discard <| Http2.CancellationToken.cancel timerStop .cancel
    Async.ofAsyncTask timer

private def receiveSocket (socket : TCP.Socket.Client) (deadline : Nat)
    (writerFailure : Option (Selector Unit) := none) :
    Async (Except HttpLean.Error (Option ByteArray)) := do
  let now ← IO.monoMsNow
  if now >= deadline then return .error .timeout
  try
    let cases : Array (Selectable (Except HttpLean.Error (Option ByteArray))) := #[
      .case (socket.recvSelector 16384) fun bytes => pure (.ok bytes),
      .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat (deadline - now)))
        fun _ => pure (.error .timeout)
    ]
    match writerFailure with
    | none => Selectable.one cases
    | some failed => Selectable.one (cases.push (.case failed fun _ => pure (.error .transport)))
  catch _ => pure (.error .transport)

/-- Bounded native write seam. Each slice settles before another is admitted;
the original absolute deadline is checked before and after every owned write.
The injected clock/write are also useful for deterministic boundary tests. -/
def sendInChunks (write : ByteArray → IO Unit) (bytes : ByteArray) (deadline : Nat)
    (clock : IO Nat := IO.monoMsNow) : IO (Except Error Unit) := do
  if (← clock) >= deadline then return .error .timeout
  for offset in [0:bytes.size:16384] do
    if (← clock) >= deadline then return .error .timeout
    try write (bytes.extract offset (offset + 16384))
    catch _ => return .error (if (← clock) >= deadline then .timeout else .transport)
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
  -- The last application record can share a read with close_notify.
  -- Validate even a known close, since fatal termination also sets peerClosed.
  let incoming ← if ← session.peerClosed then pure (.ok none)
    else (receiveSocket session.socket deadline (some session.writerFailureSelector)).block
  match incoming with
  | .error error => pure (.error error)
  | .ok none =>
      try
        session.receiveEOF
        pure (.ok none)
      catch _ => pure (.error .protocol)
  | .ok (some bytes) =>
      let plaintext ← try session.feedInbound bytes
        catch _ =>
          -- A control record can require a reply through the session writer.
          if (← session.writerFailure?).isSome then return .error .transport
          return .error .protocol
      if plaintext.any (·.isEmpty) then receiveTls session deadline
      else pure (.ok plaintext)

private def tlsConnection (bootstrap : Http2.Client.TlsBootstrap) : HttpLean.Connection := {
  send := fun bytes deadline => sendInChunks
    (fun chunk => (bootstrap.session.sendAcknowledged chunk).block) bytes deadline
  recv := fun deadline => do
    if (← IO.monoMsNow) >= deadline then return .error .timeout
    receiveTls bootstrap.session deadline
  close := bootstrap.close.block
  canReuse := do
    return !(← bootstrap.session.peerClosed) && (← bootstrap.session.writerFailure?).isNone
}

/-- The bootstrap owns verification and cleanup until it returns. After that,
only a timely HTTP/1.1 handoff transfers ownership to the managed client. -/
private def adoptTls (bootstrap : Http2.Client.TlsBootstrap) (deadline : Nat) :
    Async (Except HttpLean.Error HttpLean.Connection) := do
  let result ← try
    let selected ← bootstrap.session.alpnSelected
    if (← IO.monoMsNow) >= deadline then pure (.error HttpLean.Error.timeout)
    else if selected.isSome && selected != some "http/1.1" then pure (.error .protocol)
    -- No HTTP/1.1 request exists yet to which these bytes could belong.
    else if !bootstrap.initialInbound.isEmpty || (← bootstrap.session.peerClosed) then
      pure (.error .protocol)
    else pure (.ok (tlsConnection bootstrap))
  catch _ => pure (.error .transport)
  unless result.isOk do bootstrap.close
  pure result

def connector (config : Config) : Connector := fun url deadline => Async.block do
  withDeadline deadline fun stop => do
    if (← IO.monoMsNow) >= deadline then return .error .timeout
    let resolved ← resolve url stop
    if (← IO.monoMsNow) >= deadline then return .error .timeout
    let addresses ← match resolved with
      | .error error => return .error error
      | .ok addresses => pure addresses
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
            requireAlpn := false
            identity := config.identity
          } (some stop)
          return ← adoptTls bootstrap deadline
        else
          let socket ← TCP.Socket.Client.mk
          socket.connect address.socketAddress
          socket.noDelay
          return .ok (plainConnection socket)
      catch _ => pure ()
    if (← stop.isCancelled) || (← IO.monoMsNow) >= deadline then pure (.error .timeout)
    else pure (.error .transport)

/-- Managed HTTP/1.1 client using existing TLS/session/DNS implementations. -/
def create (config : Config := {}) : IO Client := do
  if config.identity.isSome then
    match config.client.redirects with
    | .stripCrossOrigin _ => throw (IO.userError "client identity forbids cross-origin redirects")
    | _ => pure ()
  Client.createWith (connector config) config.client

/-- Observe backpressure in loopback tests without changing the channel size
or replacing the session writer. -/
structure TestSupport.ServerProbe where
  blockedRead : Option (IO.Promise Nat) := none
  lastWrite : Option (IO.Ref (Option (AsyncTask Unit))) := none

private structure ServerConnection where
  session : Http2.Tls.ServerSession
  context : Std.CancellationContext
  probe : TestSupport.ServerProbe
  inbound : Std.CloseableChannel ByteArray
  stop : Std.CancellationToken
  reader : AsyncTask Unit

private def stopServerReader (connection : ServerConnection) : BaseIO Unit := do
  discard <| Http2.CancellationToken.cancel connection.stop .cancel
  discard <| connection.inbound.close.toBaseIO
  -- In Lean 4.35 closing a bounded channel wakes receivers only. Free the
  -- single slot so a blocked sender wakes and observes the closed channel.
  discard <| connection.inbound.tryRecv

-- Std.Http may be waiting for a handler or a write acknowledgement, with no
-- receive selector active. Keep watching for shutdown and writer failure then.
private def watchServer (connection : ServerConnection) (parent : Std.CancellationContext) :
    Async Unit := do
  let abort ← Selectable.one #[
    .case parent.doneSelector fun _ => pure true,
    .case connection.context.doneSelector fun _ => pure true,
    .case connection.session.writerFailureSelector fun _ => pure true,
    .case connection.stop.selector fun _ => pure false
  ]
  if abort then
    connection.context.cancel .cancel
    connection.session.abort
    stopServerReader connection

-- serveTlsConnection owns teardown in its finally block on every exit.
instance : Std.Http.Transport ServerConnection where
  recv connection _ := do Async.ofTask (← connection.inbound.recv)
  recvSelector connection _ := connection.inbound.recvSelector
  sendAll connection chunks := do
    try
      for chunk in chunks do
        for offset in [0:chunk.size:16384] do
          let write := connection.session.sendAcknowledged (chunk.extract offset (offset + 16384))
          match connection.probe.lastWrite with
          | none => write
          | some ref =>
            let pending ← Async.toIO write
            ref.set (some pending)
            Async.ofAsyncTask pending
    catch error =>
      connection.context.cancel .cancel
      throw error

private def serverConnection (session : Http2.Tls.ServerSession) (initial : ByteArray)
    (context : Std.CancellationContext) (maximumRecvSize : Nat)
    (probe : TestSupport.ServerProbe) : IO ServerConnection := do
  let inbound ← Std.CloseableChannel.new (α := ByteArray) (some 1)
  let stop ← Std.CancellationToken.new
  let limit := max 1 maximumRecvSize
  let deliver : ByteArray → Async Bool := fun bytes => do
    for index in [0:(bytes.size + limit - 1) / limit] do
      let offset := index * limit
      let chunk := bytes.extract offset (offset + limit)
      let sent ← inbound.send chunk
      if let some signal := probe.blockedRead then
        unless ← IO.hasFinished sent do signal.resolve chunk.size
      if !(← Async.ofTask sent).isOk then return false
    return true
  let reader ← Async.toIO do
    try
      unless ← deliver initial do return
      repeat
        let some plaintext ← session.recvApp 16384 (some stop) | break
        unless ← deliver plaintext do break
    catch error =>
      -- Std.Http closes the request stream even on a transport exception.
      -- Handlers must observe cancellation before that can look like EOF.
      context.cancel .cancel
      throw error
    finally discard <| inbound.close.toBaseIO
  pure { session, context, probe, inbound, stop, reader }

private def serveTls (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config)
    (application : Server.Application) (http : Std.Http.Config) (handshakeTimeoutMs : Nat)
    (probe : TestSupport.ServerProbe) : ContextAsync Unit := do
  let parent ← ContextAsync.getContext
  if ← parent.isCancelled then throw (IO.userError "TLS server handshake cancelled")
  let deadline := (← IO.monoMsNow) + handshakeTimeoutMs
  let clientAuth ← tls.clientAuth.mapM fun policy => do
    pure { policy with now := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt }
  if (← IO.monoMsNow) >= deadline then throw (IO.userError "TLS handshake timed out")
  let (session, initial) ← withDeadline deadline (fun stop =>
    Http2.Tls.ServerSession.establishWithLeftover socket
      { tls with alpnProtocols := ["http/1.1"], clientAuth } 16384 (some stop)) (some parent.token)
  try
    if (← IO.monoMsNow) >= deadline then throw (IO.userError "TLS handshake timed out")
    let context ← parent.fork
    try
      if ← context.isCancelled then throw (IO.userError "TLS server handshake cancelled")
      let connection ← serverConnection session initial context http.maximumRecvSize probe
      let watcher ← Async.toIO (watchServer connection parent)
      try ContextAsync.runIn context (Std.Http.Server.serveConnection connection application http)
      finally
        stopServerReader connection
        try Async.ofAsyncTask watcher
        -- Propagate a reader fault to the accepted socket's owner as well.
        finally Async.ofAsyncTask connection.reader
    finally context.cancel .cancel
  finally session.close

/-- Adapt one accepted socket to the standard H1 server. The caller owns
admission and supplies fresh per-handshake entropy and a cancellation context.
Client-certificate verification uses the current time for this connection. -/
def serveTlsConnection (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config)
    (application : Server.Application) (http : Std.Http.Config := {})
    (handshakeTimeoutMs : Nat := 10000) : ContextAsync Unit :=
  serveTls socket tls application http handshakeTimeoutMs {}

/-- Run the same adapter with observations for the shutdown tests. -/
def TestSupport.serveTlsConnection (socket : TCP.Socket.Client) (tls : _root_.Tls.Server.Config)
    (application : Server.Application) (http : Std.Http.Config)
    (probe : TestSupport.ServerProbe) : ContextAsync Unit :=
  serveTls socket tls application http 10000 probe

end HttpLean.Transport
