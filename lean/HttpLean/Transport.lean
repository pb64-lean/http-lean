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
    Selectable.one #[
      .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat remaining)) fun _ =>
        discard <| Http2.CancellationToken.cancel stop .deadline,
      .case timerStop.selector fun _ => pure ()
    ]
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
  for offset in [0:bytes.size:16384] do
    if (← clock) >= deadline then return .error .timeout
    try write (bytes.extract offset (offset + 16384))
    catch _ => return .error (if (← clock) >= deadline then .timeout else .transport)
    if (← clock) >= deadline then return .error .timeout
  pure (.ok ())

private def pollPlainReuse (socket : TCP.Socket.Client)
    (cancel : Task (Option (Except IO.Error Bool)) → IO Unit) : IO Bool := Async.block do
  -- Keep only the task. Cancelling a pending watch drops libuv's reference
  -- to the promise, which settles the task to none once the last owner lets go.
  let ready := (← socket.native.waitReadable).result?
  try Async.sleep 0
  finally cancel ready
  -- A callback can win right up to cancelRecv acquiring the libuv lock.
  -- Any callback result (data, EOF or error) retires the idle socket.
  return (← Async.ofTask ready).isNone

/-- Let a loopback peer trigger readiness at the start of cancellation. -/
def TestSupport.pollPlainReuse (socket : TCP.Socket.Client)
    (beforeCancel : Task (Option (Except IO.Error Bool)) → IO Unit) : IO Bool :=
  HttpLean.Transport.pollPlainReuse socket fun ready => do
    try beforeCancel ready
    finally socket.native.cancelRecv

private def plainConnection (socket : TCP.Socket.Client) : HttpLean.Connection := {
  send := fun bytes deadline => sendInChunks (fun chunk => (socket.send chunk).block) bytes deadline
  recv := fun deadline => (receiveSocket socket deadline).block
  prepareReuse := fun _ => pollPlainReuse socket fun _ => socket.native.cancelRecv
  -- No retained background task. Consuming this closure releases its sole
  -- source-level socket owner and lets the native external finalizer close it.
  close := pure ()
}

-- The session owns authenticated EOF, post-handshake control messages and
-- the race between socket readiness, writer failure and the absolute deadline.
private def receiveTls (session : Http2.Tls.ClientSession) (deadline : Nat) :
    IO (Except HttpLean.Error (Option ByteArray)) := do
  if (← IO.monoMsNow) >= deadline then return .error .timeout
  try
    return .ok (← (session.recvApp (deadlineMs := some deadline)).block)
  catch error =>
    if (← IO.monoMsNow) >= deadline then return .error .timeout
    if (← session.writerFailure?).isSome then return .error .transport
    match error with
    | .userError _ => return .error .protocol
    | _ => return .error .transport

private def tlsConnection (bootstrap : Http2.Client.TlsBootstrap) : HttpLean.Connection := {
  send := fun bytes deadline => sendInChunks
    (fun chunk => (bootstrap.session.sendAcknowledged chunk (some deadline)).block) bytes deadline
  recv := receiveTls bootstrap.session
  close := bootstrap.close.block
  canReuse := do
    return !(← bootstrap.session.peerClosed) && (← bootstrap.session.writerFailure?).isNone
  prepareReuse := fun deadline => do
    -- Resolve partial ciphertext and poll for any data received while idle.
    -- The pool retires this exact connection on any error, before submission.
    (bootstrap.session.ensureNoUnsolicitedApplicationData .empty deadline).block
    return true
}

/-- The bootstrap owns verification and cleanup until it returns. After that,
only a timely HTTP/1.1 handoff transfers ownership to the managed client. -/
private def adoptTls (bootstrap : Http2.Client.TlsBootstrap) (deadline : Nat) :
    Async (Except HttpLean.Error HttpLean.Connection) := do
  let result ← try
    let selected ← bootstrap.session.alpnSelected
    if (← IO.monoMsNow) >= deadline then pure (.error HttpLean.Error.timeout)
    else if selected.isSome && selected != some "http/1.1" then pure (.error .protocol)
    else
      bootstrap.session.ensureNoUnsolicitedApplicationData bootstrap.initialInbound deadline
      pure (.ok (tlsConnection bootstrap))
  catch _ =>
    if (← IO.monoMsNow) >= deadline then pure (.error .timeout)
    else if (← bootstrap.session.writerFailure?).isSome then pure (.error .transport)
    else pure (.error .protocol)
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
          } (some stop) (some deadline)
          return ← adoptTls bootstrap deadline
        else
          let socket ← TCP.Socket.Client.mk
          socket.connect address.socketAddress
          socket.noDelay
          return .ok (plainConnection socket)
      catch error =>
        if (← stop.isCancelled) || (← IO.monoMsNow) >= deadline then return .error .timeout
        -- bootstrapTlsAsync also checks for unsolicited HTTP/1 data before
        -- handing back the verified session. TLS rejections are terminal.
        if url.scheme.useTls && error matches .userError _ then return .error .protocol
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
    -- A reader abort also signals this selector. Only a writer failure or
    -- parent shutdown needs the watcher to initiate teardown.
    .case connection.session.writerFailureSelector fun _ => do
      return (← connection.session.writerFailure?).isSome,
    .case connection.stop.selector fun _ => pure false
  ]
  if abort then
    connection.context.cancel ((← parent.getCancellationReason).getD .cancel)
    stopServerReader connection
    connection.session.abort

-- serveTlsConnection owns teardown in its finally block on every exit.
instance : Std.Http.Transport ServerConnection where
  recv connection _ := do Async.ofTask (← connection.inbound.recv)
  recvSelector connection _ := connection.inbound.recvSelector
  sendAll connection chunks := do
    try
      if ← connection.context.isCancelled then throw (IO.userError "TLS connection cancelled")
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
      -- recvApp also wakes when the writer fails or is stopped. Those exits
      -- belong to the shutdown watcher, not the reader's fault path.
      if ← stop.isCancelled then return
      if (← session.writerFailure?).isSome then
        context.cancel .cancel
        return
      -- A local record failure can already have queued a fatal alert. Wake
      -- handlers and any blocked application ACK, preserving that alert for
      -- session.close. A peer fatal alert has no reply. Authenticated EOF
      -- takes the normal channel-close path so Std can validate HTTP framing.
      context.cancel .cancel
      session.abort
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
  let (session, initial) ← Http2.Tls.ServerSession.establishWithLeftover socket
    { tls with alpnProtocols := ["http/1.1"], clientAuth }
    (stopToken := some parent.token) (deadlineMs := some deadline)
  try
    if (← IO.monoMsNow) >= deadline then throw (IO.userError "TLS handshake timed out")
    -- A fork leaves a child ID in the long-lived parent even after cancel.
    -- The joined watcher below forwards shutdown to this independent root.
    let context ← Std.CancellationContext.new
    try
      if ← parent.isCancelled then throw (IO.userError "TLS server handshake cancelled")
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
