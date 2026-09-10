import HttpLean.Protocol
import Std.Sync.Mutex

namespace HttpLean

/-- An exact, exclusively owned H1 connection. Deadlines are absolute monotonic
milliseconds. Adapters must not return while detached work still owns resources. -/
structure Connection where
  send : ByteArray → Nat → IO (Except Error Unit)
  recv : Nat → IO (Except Error (Option ByteArray))
  close : IO Unit

abbrev Connector := Url.Uri → Nat → IO (Except Error Connection)

namespace Client

private structure Idle where
  origin : String
  connection : Connection
  since : Nat

private structure State where
  closed : Bool := false
  active : Nat := 0
  idle : Array Idle := #[]

private def origin (url : Url.Uri) : String :=
  s!"{url.scheme.text}://{(toString url.host).toLower}:{url.effectivePort}"

private def redirectStatus (status : Nat) : Bool :=
  #[301, 302, 303, 307, 308].contains status

private def maxRedirects : RedirectPolicy → Nat
  | .disabled => 0
  | .sameOrigin count | .stripCrossOrigin count => count

/-- No implicit POST-to-GET rewriting. Redirecting an unsafe method is denied
except 303, whose defined semantics explicitly replace it with a bodyless GET. -/
def redirectRequest (policy : RedirectPolicy) (request : Request)
    (current : Url.Uri) (response : Response) : Except Error Request := do
  let some location := response.headers.get? "location" | throw .redirectDenied
  if (response.headers.filter fun pair => pair.1.toLower == "location").size != 1 then
    throw .redirectDenied
  let target ← (Url.resolveLocation current location).mapError fun _ => Error.redirectDenied
  let same := origin current == origin target
  match policy with
  | .disabled => throw .redirectDenied
  | .sameOrigin _ => if !same then throw .redirectDenied
  | .stripCrossOrigin _ => pure ()
  let rewritten := response.status == 303 && request.method != "HEAD"
  if !same && !rewritten && !request.body.isEmpty then throw .redirectDenied
  if !rewritten && request.method != "GET" && request.method != "HEAD" then
    throw .redirectDenied
  let headers := if !same then #[] else request.headers
  let headers := if rewritten then headers.filter fun pair =>
      !(#["content-type", "content-encoding", "content-language", "content-location", "digest"].contains pair.1.toLower)
    else headers
  pure { request with
    url := target.absoluteUri
    method := if rewritten then "GET" else request.method
    body := if rewritten then ByteArray.empty else request.body
    headers
  }

private def safeClose (connection : Connection) : IO Unit :=
  try connection.close catch _ => pure ()

private def takeIdle (state : Std.Mutex State) (key : String) (now : Nat)
    (config : Config) : IO (Except Error (Option Connection)) := do
  let result ← state.atomically do
    let current ← get
    if current.closed then return (.error Error.closed, #[])
    if current.active >= config.maximumConnections then return (.error Error.busy, #[])
    let (expired, live) := current.idle.partition fun idle => now - idle.since >= config.idleTimeoutMs
    let chosen := live.find? fun idle => idle.origin == key
    let idle := match live.findIdx? fun idle => idle.origin == key with
      | some index => live.eraseIdxIfInBounds index
      | none => live
    set { current with active := current.active + 1, idle }
    pure (.ok (chosen.map (·.connection)), expired)
  for idle in result.2 do safeClose idle.connection
  pure result.1

private def release (state : Std.Mutex State) (config : Config) (key : String)
    (connection : Option Connection) (reuse : Bool) (now : Nat) : IO Unit := do
  let close? ← state.atomically do
    let current ← get
    match connection with
    | some connection =>
        if reuse && !current.closed && current.idle.size < config.maximumIdleConnections then
          set { current with
            active := current.active - 1
            idle := current.idle.push { origin := key, connection, since := now }
          }
          pure none
        else
          -- Keep the admission count until exact transport retirement completes.
          pure (some connection)
    | none =>
        set { current with active := current.active - 1 }
        pure none
  if let some connection := close? then
    safeClose connection
    state.atomically do modify fun current => { current with active := current.active - 1 }

private partial def receive (connection : Connection) (decoder : Protocol.Decoder)
    (deadline : Nat) (sink : BodySink) (redirects : Bool) (count : Nat) :
    IO (Except Error (Response × Bool × Nat)) := do
  let (chunks, decoder) := decoder.takeChunks
  let mut count := count
  for chunk in chunks do
    count := count + chunk.size
    if !(redirects && (decoder.status?.map redirectStatus).getD false) then
      try sink chunk catch _ => return .error .sinkFailed
  match decoder.completed? with
  | .error error => return .error error
  | .ok (some (response, reuse)) => return .ok (response, reuse, count)
  | .ok none => pure ()
  match ← connection.recv deadline with
  | .error error => pure (.error error)
  | .ok bytes? =>
      let decoded : Except Error Protocol.Decoder := match bytes? with
        | some bytes => if bytes.isEmpty then .error Error.protocol else decoder.feed bytes
        | none => decoder.finish
      match decoded with
      | .error error => pure (.error error)
      | .ok decoder => receive connection decoder deadline sink redirects count

private partial def sendUpload (connection : Connection) (body : UploadBody)
    (remaining deadline : Nat) (clock : IO Nat) : IO (Except Error Unit) := do
  if (← clock) >= deadline then return .error .timeout
  let chunk? ← try body.next catch _ => return .error .sourceFailed
  if (← clock) >= deadline then return .error .timeout
  match chunk? with
  | none => pure (if remaining == 0 then .ok () else .error .lengthMismatch)
  | some chunk =>
      if chunk.isEmpty || chunk.size > remaining then return .error .lengthMismatch
      match ← connection.send chunk deadline with
      | .error error => pure (.error error)
      | .ok () => sendUpload connection body (remaining - chunk.size) deadline clock

private def oneHop (state : Std.Mutex State) (connector : Connector)
    (config : Config) (clock : IO Nat) (request : Request) (url : Url.Uri)
    (deadline remaining : Nat) (sink : BodySink)
    (upload? : Option UploadBody := none) : IO (Except Error (Response × Nat)) := do
  let rendered := match upload? with
    | none => Protocol.renderRequest config request url
    | some body => Protocol.renderHead config request url body.length
  let bytes ← match rendered with
    | .error error => return .error error
    | .ok bytes => pure bytes
  let now ← clock
  if now >= deadline then return .error .timeout
  let idle? ← match ← takeIdle state (origin url) now config with
    | .error error => return .error error
    | .ok idle? => pure idle?
  let connection? ← IO.mkRef idle?
  let reusable ← IO.mkRef false
  try
    let connection ← match idle? with
      | some connection => pure connection
      | none =>
          match ← connector url deadline with
          | .error error => return .error error
          | .ok connection =>
              connection?.set (some connection)
              pure connection
    if (← clock) >= deadline then return .error .timeout
    match ← connection.send bytes deadline with
    | .error error => return .error error
    | .ok () => pure ()
    if let some body := upload? then
      match ← sendUpload connection body body.length deadline clock with
      | .error error => return .error error
      | .ok () => pure ()
    if (← clock) >= deadline then return .error .timeout
    let result ← receive connection (Protocol.Decoder.create config request.method remaining)
      deadline sink (config.redirects != .disabled) 0
    if (← clock) >= deadline then return .error .timeout
    match result with
    | .error error => pure (.error error)
    | .ok (response, reuse, count) =>
        reusable.set reuse
        pure (.ok (response, count))
  catch _ => pure (.error .transport)
  finally
    release state config (origin url) (← connection?.get) (← reusable.get) (← clock)

private def sendLoop (state : Std.Mutex State) (connector : Connector)
    (config : Config) (clock : IO Nat) (request : Request) (deadline remaining : Nat)
    (sink : BodySink) : Nat → IO (Except Error Response)
  | 0 => pure (.error .redirectLimit)
  | fuel + 1 => do
      let url ← match Url.parseInitial request.url with
        | .error _ => return .error .invalidUrl
        | .ok url => pure url
      let (response, bytes) ← match ← oneHop state connector config clock request url deadline remaining sink with
        | .error error => return .error error
        | .ok value => pure value
      if !redirectStatus response.status || config.redirects == .disabled then return .ok response
      let next ← match redirectRequest config.redirects request url response with
        | .error error => return .error error
        | .ok next => pure next
      sendLoop state connector config clock next deadline (remaining - bytes) sink fuel

/-- Injectable transport constructor. No automatic retries occur, including for
stale pooled connections: a failed write/read may have committed server effects. -/
def createWith (connector : Connector) (config : Config := {})
    (clock : IO Nat := IO.monoMsNow) : IO Client := do
  if config.timeoutMs == 0 || config.maximumConnections == 0 || config.maximumHeaderBytes == 0 then
    throw (IO.userError "invalid HTTP client configuration")
  let state ← Std.Mutex.new ({} : State)
  let closed ← IO.Promise.new
  let streamBefore := fun request deadline sink => do
    sendLoop state connector config clock request (min deadline ((← clock) + config.timeoutMs))
      config.maximumResponseBytes sink (maxRedirects config.redirects + 1)
  let stream := fun request sink => do
    streamBefore request ((← clock) + config.timeoutMs) sink
  let sendBefore := fun request deadline => do
    let body ← IO.mkRef ByteArray.empty
    let result ← streamBefore request deadline fun bytes => body.modify (· ++ bytes)
    let bytes ← body.get
    pure <| result.map fun response => { response with body := bytes }
  pure {
    stream
    streamBefore
    sendBefore
    upload := fun request body sink => do
      if !request.body.isEmpty then return .error .invalidConfig
      let url ← match Url.parseInitial request.url with
        | .error _ => return .error .invalidUrl
        | .ok url => pure url
      let result ← oneHop state connector { config with redirects := .disabled }
        clock request url ((← clock) + config.timeoutMs) config.maximumResponseBytes
        sink (some body)
      pure (result.map Prod.fst)
    send := fun request => do
      sendBefore request ((← clock) + config.timeoutMs)
    close := do
      let idle? ← state.atomically do
        let current ← get
        if current.closed then return none
        set { current with closed := true, idle := #[] }
        pure (some current.idle)
      match idle? with
      | none => discard <| IO.wait closed.result?
      | some idle =>
          for entry in idle do safeClose entry.connection
          while (← state.atomically do return (← get).active) != 0 do IO.sleep 1
          closed.resolve ()
  }

end Client
end HttpLean
