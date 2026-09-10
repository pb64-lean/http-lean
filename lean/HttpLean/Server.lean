import HttpLean.Types
import Lean.Data.Json

namespace HttpLean.Server

open Std.Async

structure Incoming where
  method : String
  path : Array String
  /-- Std's structured request-target serialization. Query form encoding can
  normalize equivalent spellings; do not use this for raw-wire signatures. -/
  target : String
  headers : Headers
  body : Std.Http.Body.Stream

abbrev Handler := Incoming → ContextAsync Response
abbrev Middleware := Handler → Handler

def text (status : Nat) (body : String) : Response :=
  { status, headers := #[("content-type", "text/plain; charset=utf-8")], body := body.toUTF8 }

def json [Lean.ToJson α] (status : Nat) (value : α) : Response :=
  { status, headers := #[("content-type", "application/json")], body := (Lean.toJson value).compress.toUTF8 }

/-- Read without appending an over-limit chunk. Cancellation is distinct from
normal end-of-body, so a truncated JSON document cannot become valid by accident. -/
partial def readBody (incoming : Incoming) (maximum : Nat) :
    ContextAsync (Except Response ByteArray) := do
  let rec loop (bytes : ByteArray) : ContextAsync (Except Response ByteArray) := do
    let chunk? ← Std.Http.Body.Stream.NextChunk.nextChunk incoming.body
    if ← ContextAsync.isCancelled then return .error (text 408 "request cancelled")
    match chunk? with
    | none => pure (.ok bytes)
    | some chunk =>
        if bytes.size + chunk.data.size > maximum then
          return .error (text 413 "request body too large")
        loop (bytes ++ chunk.data)
  loop ByteArray.empty

def jsonBody [Lean.FromJson α] (incoming : Incoming) (maximum : Nat := 1024 * 1024) :
    ContextAsync (Except Response α) := do
  let media := (incoming.headers.get? "content-type").getD ""
  if ((media.splitOn ";").headD "").trimAscii.toString.toLower != "application/json" then
    return .error (text 415 "application/json required")
  let bytes ← match ← readBody incoming maximum with
    | .error response => return .error response
    | .ok bytes => pure bytes
  let some source := String.fromUTF8? bytes | return .error (text 400 "invalid UTF-8")
  let value ← match Lean.Json.parse source with
    | .error _ => return .error (text 400 "invalid JSON")
    | .ok value => pure value
  pure <| (Lean.fromJson? value).mapError fun _ => text 422 "JSON validation failed"

/-- Typed route patterns consume a prefix; a route matches only when all path
segments were consumed. Literal and capture combinators cannot silently accept
an unexpected trailing path. -/
structure Path (α : Type) where
  parse : List String → Option (α × List String)

namespace Path

def root : Path Unit := ⟨fun parts => some ((), parts)⟩

def literal (value : String) : Path Unit := ⟨fun parts => do
  let first :: rest := parts | none
  if first == value then some ((), rest) else none⟩

def segment : Path String := ⟨fun parts => do
  let first :: rest := parts | none
  if first.isEmpty then none else some (first, rest)⟩

def nat : Path Nat := ⟨fun parts => do
  let first :: rest := parts | none
  let value ← first.toNat?
  some (value, rest)⟩

def append (left : Path α) (right : Path β) : Path (α × β) := ⟨fun parts => do
  let (first, parts) ← left.parse parts
  let (second, parts) ← right.parse parts
  some ((first, second), parts)⟩

def map (f : α → β) (path : Path α) : Path β := ⟨fun parts => do
  let (value, rest) ← path.parse parts
  some (f value, rest)⟩

def match? (path : Path α) (parts : Array String) : Option α := do
  let (value, remaining) ← path.parse parts.toList
  if remaining.isEmpty then some value else none

end Path

structure Route where
  method : String
  matchHandler : Array String → Option Handler

def route (method : String) (path : Path α) (handler : α → Handler) : Route :=
  { method, matchHandler := fun parts => (path.match? parts).map handler }

structure Router where
  routes : Array Route := #[]

def Router.handle (router : Router) : Handler := fun request => do
  let mut allowed : Array String := #[]
  for route in router.routes do
    if let some handler := route.matchHandler request.path then
      if route.method == request.method then return ← handler request
      if !allowed.contains route.method then allowed := allowed.push route.method
  if allowed.isEmpty then pure (text 404 "not found")
  else pure { (text 405 "method not allowed") with
    headers := #[("allow", String.intercalate ", " allowed.toList)] }

def middleware (layers : Array Middleware) (handler : Handler) : Handler :=
  layers.foldr (fun layer next => layer next) handler

/-- Stable error boundary: exception diagnostics never enter response bodies. -/
def recover : Middleware := fun next request => do
  try next request catch _ => pure (text 500 "internal server error")

structure Application where
  handle : Handler

private def incoming (request : Std.Http.Request Std.Http.Body.Stream) : Option Incoming := do
  let path := request.line.uri.path
  let segments ← path.segments.mapM (·.decode)
  let segments := if segments == #[""] then #[] else segments
  some {
    method := toString request.line.method
    path := segments
    target := toString request.line.uri
    headers := request.line.headers.toArray.map fun (name, value) => (toString name, toString value)
    body := request.body
  }

def toStdResponse (response : Response) : Async (Std.Http.Response Std.Http.Body.Full) := do
  let some status := Std.Http.Status.ofCode none response.status.toUInt16
    | throw (IO.userError "invalid application response status")
  if response.status > 599 || response.status < 200 then
    throw (IO.userError "invalid application response status")
  let mut headers := Std.Http.Headers.empty
  for (name, value) in response.headers do
    if #["content-length", "transfer-encoding", "connection", "upgrade"].contains name.toLower then
      throw (IO.userError "application cannot override transport framing")
    let some updated := headers.insert? name value
      | throw (IO.userError "invalid application response header")
    headers := updated
  (Std.Http.Response.new.status status |>.headers headers).bytes response.body

instance : Std.Http.Server.Handler Application where
  ResponseBody := Std.Http.Body.Full
  onRequest app request := do
    let response ← match incoming request with
      | none => pure (text 400 "invalid request target")
      | some request => recover app.handle request
    try toStdResponse response catch _ => toStdResponse (text 500 "internal server error")

/-- The standard server retains ownership of listeners, connections and handlers.
Set its request, header, keep-alive, connection and shutdown limits explicitly. -/
def serve (address : Std.Net.SocketAddress) (application : Application)
    (config : Std.Http.Config := {}) : Async Std.Http.Server :=
  Std.Http.Server.serve address application config

end HttpLean.Server
