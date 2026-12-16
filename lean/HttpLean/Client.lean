import HttpLean.Protocol
import Std.Sync.Mutex

namespace HttpLean

/-- An exact, exclusively owned H1 connection. Deadlines are absolute monotonic
milliseconds. Adapters must not return while detached work still owns resources. -/
structure Connection where
  send : ByteArray → Nat → IO (Except Error Unit)
  recv : Nat → IO (Except Error (Option ByteArray))
  close : IO Unit
  /-- Checked on release and again on checkout in case the transport failed
  while idle. Inspect local state only, without a new read. -/
  canReuse : optParam (IO Bool) (pure true) := pure true
  /-- Exclusive checkout, before any new request bytes. Check for idle input
  or finish a pending control record under this request's absolute deadline.
  A failed check retires the idle connection without submitting a request. -/
  prepareReuse : optParam (Nat → IO Bool) (fun _ => pure true) := fun _ => pure true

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

/-- Origin key shared by redirect policy and connection pooling. -/
def origin (url : Url.Uri) : String :=
  s!"{url.scheme.text}://{(toString url.host).toLower}:{url.effectivePort}"

private def redirectStatus (status : Nat) : Bool :=
  #[301, 302, 303, 307, 308].contains status

private def maxRedirects : RedirectPolicy → Nat
  | .disabled => 0
  | .sameOrigin count | .stripCrossOrigin count => count

private def redirectTo (policy : RedirectPolicy) (request : Request)
    (current target : Url.Uri) (response : Response) : Except Error Request := do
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

/-- No implicit POST-to-GET rewriting. Redirecting an unsafe method is denied
except 303, whose defined semantics explicitly replace it with a bodyless GET. -/
def redirectRequest (policy : RedirectPolicy) (request : Request)
    (current : Url.Uri) (response : Response) : Except Error Request := do
  let some location := response.headers.get? "location" | throw .redirectDenied
  if (response.headers.filter fun pair => pair.1.toLower == "location").size != 1 then
    throw .redirectDenied
  let target ← (Url.resolveLocation current location).mapError fun _ => Error.redirectDenied
  redirectTo policy request current target response

private theorem redirectTo_safeMethod (policy : RedirectPolicy) (request next : Request)
    (current target : Url.Uri) (response : Response)
    (success : redirectTo policy request current target response = .ok next) :
    next.method = "GET" ∨ next.method = "HEAD" := by
  cases policy <;>
    simp only [redirectTo, bind, Except.bind, pure, Except.pure, throw, throwThe] at success
  all_goals repeat first | contradiction | split at success
  all_goals cases success
  all_goals simp_all
  all_goals by_cases request.method = "GET" <;> simp_all

private theorem redirectTo_url (policy : RedirectPolicy) (request next : Request)
    (current target : Url.Uri) (response : Response)
    (success : redirectTo policy request current target response = .ok next) :
    next.url = target.absoluteUri := by
  cases policy <;>
    simp only [redirectTo, bind, Except.bind, pure, Except.pure, throw, throwThe] at success
  all_goals repeat first | contradiction | split at success
  all_goals cases success
  all_goals rfl

/-- A successful redirect uses the target resolved from the response Location. -/
theorem redirectRequest_target (policy : RedirectPolicy) (request next : Request)
    (current : Url.Uri) (response : Response)
    (success : redirectRequest policy request current response = .ok next) :
    ∃ location target, response.headers.get? "location" = some location ∧
      Url.resolveLocation current location = .ok target ∧ next.url = target.absoluteUri := by
  cases located : response.headers.get? "location" with
  | none => simp [redirectRequest, located] at success
  | some location =>
    simp only [redirectRequest, located, bind, Except.bind, throw, throwThe] at success
    split at success
    · contradiction
    · cases resolved : Url.resolveLocation current location with
      | error error => simp [resolved, Except.mapError] at success
      | ok target =>
        simp only [resolved, Except.mapError] at success
        exact ⟨location, target, rfl, resolved, redirectTo_url _ _ _ _ _ _ success⟩

/-- A successful redirect only constructs a GET or HEAD request. -/
theorem redirectRequest_safeMethod (policy : RedirectPolicy) (request next : Request)
    (current : Url.Uri) (response : Response)
    (success : redirectRequest policy request current response = .ok next) :
    next.method = "GET" ∨ next.method = "HEAD" := by
  simp only [redirectRequest, bind, Except.bind, throw, throwThe,
    Except.mapError] at success
  repeat first | contradiction | split at success
  all_goals first
    | exact redirectTo_safeMethod _ _ _ _ _ _ success
    | change (Except.error Error.redirectDenied : Except Error Request) = .ok next at success
      contradiction

/-- Crossing an origin boundary removes every caller header and body byte. -/
theorem redirectRequest_crossOrigin (policy : RedirectPolicy) (request next : Request)
    (current target : Url.Uri) (response : Response) (location : String)
    (located : response.headers.get? "location" = some location)
    (resolved : Url.resolveLocation current location = .ok target)
    (different : origin current ≠ origin target)
    (success : redirectRequest policy request current response = .ok next) :
    next.headers = #[] ∧ next.body = ByteArray.empty := by
  simp only [redirectRequest, located, resolved, bind, Except.bind,
    throw, throwThe, Except.mapError] at success
  split at success
  · contradiction
  · cases policy <;>
      simp only [redirectTo, bind, Except.bind, pure, Except.pure, throw, throwThe] at success
    all_goals repeat first | contradiction | split at success
    all_goals cases success
    all_goals simp_all
    all_goals
      apply ByteArray.ext
      have empty : request.body.isEmpty = true := by assumption
      have zero : request.body.data.size = 0 := by
        simpa only [ByteArray.isEmpty, beq_iff_eq, ByteArray.size_data] using empty
      exact Array.eq_empty_of_size_eq_zero zero

/-- Same-origin policy only accepts targets with the original origin key. -/
theorem redirectRequest_sameOrigin (maximum : Nat) (request next : Request)
    (current target : Url.Uri) (response : Response) (location : String)
    (located : response.headers.get? "location" = some location)
    (resolved : Url.resolveLocation current location = .ok target)
    (success : redirectRequest (.sameOrigin maximum) request current response = .ok next) :
    origin current = origin target := by
  by_cases same : origin current = origin target
  · exact same
  · simp only [redirectRequest, located, resolved, bind, Except.bind,
      throw, throwThe, Except.mapError] at success
    split at success
    · contradiction
    · simp [redirectTo, same, throw, throwThe, bind, Except.bind] at success

private def safeClose (connection : Connection) : BaseIO Unit :=
  discard connection.close.toBaseIO

private def safeCanReuse (connection : Connection) : IO Bool :=
  try connection.canReuse catch _ => pure false

private def admitRequest (state : Std.Mutex State) (config : Config) (now : Nat) :
    BaseIO (Except Error (Array Idle × Nat)) :=
  state.atomically do
    let current ← get
    if current.closed then return Except.error Error.closed
    if current.active >= config.maximumConnections then return Except.error Error.busy
    let (expired, live) := current.idle.partition fun idle => now - idle.since >= config.idleTimeoutMs
    set { current with active := current.active + 1, idle := live }
    return .ok (expired, live.size)

private def takeIdle (state : Std.Mutex State) (key : String) (count deadline : Nat)
    (clock : IO Nat) (owned : IO.Ref (Option Connection)) : IO Unit := do
  for _ in [:count] do
    if (← clock) >= deadline then break
    let candidate ← state.atomically do
      let current ← get
      let some i := current.idle.findIdx? (·.origin == key) | return none
      set { current with idle := current.idle.eraseIdxIfInBounds i }
      return current.idle[i]?.map (·.connection)
    let some connection := candidate | break
    -- The admission's finalizer owns the candidate before any fallible check.
    owned.set (some connection)
    if (← safeCanReuse connection) && (← clock) < deadline then
      let ready ← try connection.prepareReuse deadline catch _ => pure false
      if ready then return
    safeClose connection
    owned.set none

private def release (state : Std.Mutex State) (config : Config) (key : String)
    (connection? : Option Connection) (idleSince? : Option Nat) : BaseIO Unit := do
  if let some connection := connection? then
    if let some since := idleSince? then
      let pooled ← state.atomically do
        let current ← get
        if current.closed || current.idle.size >= config.maximumIdleConnections then return false
        set { current with
          active := current.active - 1
          idle := current.idle.push { origin := key, connection, since }
        }
        return true
      if pooled then return
    -- Keep the admission count until exact transport retirement completes.
    safeClose connection
  state.atomically do modify fun current => { current with active := current.active - 1 }

private partial def receive (connection : Connection) (decoder : Protocol.Decoder)
    (deadline : Nat) (clock : IO Nat) (sink : BodySink) (redirects : Bool) (count : Nat) :
    IO (Except Error (Response × Bool × Nat)) := do
  let (chunks, decoder) := decoder.takeChunks
  let mut count := count
  for chunk in chunks do
    count := count + chunk.size
    if !(redirects && (decoder.status?.map redirectStatus).getD false) then
      if (← clock) >= deadline then return .error .timeout
      try sink chunk catch _ => return .error .sinkFailed
  match decoder.completed? with
  | .error error => return .error error
  | .ok (some (response, reuse)) => return .ok (response, reuse, count)
  | .ok none => pure ()
  if (← clock) >= deadline then return .error .timeout
  let incoming ← connection.recv deadline
  if (← clock) >= deadline then return .error .timeout
  match incoming with
  | .error error => pure (.error error)
  | .ok bytes? =>
      let decoded : Except Error Protocol.Decoder := match bytes? with
        | some bytes => if bytes.isEmpty then .error Error.protocol else decoder.feed bytes
        | none => decoder.finish
      match decoded with
      | .error error => pure (.error error)
      | .ok decoder => receive connection decoder deadline clock sink redirects count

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
  let key := origin url
  let owned ← IO.mkRef (none : Option Connection)
  let idleSince? ← IO.mkRef (none : Option Nat)
  let (expired, count) ← match ← admitRequest state config now with
    | .error error => return .error error
    | .ok entries => pure entries
  try
    for idle in expired do safeClose idle.connection
    takeIdle state key count deadline clock owned
    let connection ← match ← owned.get with
      | some connection => pure connection
      | none =>
          -- Retiring an unusable idle connection can consume the budget.
          if (← clock) >= deadline then return .error .timeout
          match ← connector url deadline with
          | .error error => return .error error
          | .ok connection =>
              owned.set (some connection)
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
      deadline clock sink (config.redirects != .disabled) 0
    if (← clock) >= deadline then return .error .timeout
    match result with
    | .error error => pure (.error error)
    | .ok (response, reuse, count) =>
        -- A missing timestamp prevents pooling but preserves the complete response.
        if reuse then
          if ← safeCanReuse connection then
            idleSince?.set (← clock.toBaseIO).toOption
        pure (.ok (response, count))
  catch _ => pure (.error .transport)
  finally
    release state config key (← owned.get) (← idleSince?.get)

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
