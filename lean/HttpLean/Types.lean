import Std.Http

namespace HttpLean

abbrev Headers := Array (String × String)

def Headers.get? (headers : Headers) (name : String) : Option String :=
  (headers.find? fun pair => pair.1.toLower == name.toLower).map Prod.snd

structure Request where
  method : String := "GET"
  url : String
  headers : Headers := #[]
  body : ByteArray := ByteArray.empty
  deriving Inhabited

structure Response where
  status : Nat
  headers : Headers := #[]
  body : ByteArray := ByteArray.empty
  deriving Inhabited

/-- Payload-free errors deliberately exclude URLs, credentials and peer bytes. -/
inductive Error where
  | invalidUrl | invalidMethod | invalidHeader | invalidConfig
  | requestTooLarge | responseTooLarge | protocol | transport | timeout
  | closed | busy | redirectDenied | redirectLimit | sinkFailed
  | sourceFailed | lengthMismatch | unsupported | unsupportedHeader
  deriving BEq, Repr, Inhabited

instance : ToString Error := ⟨fun error => reprStr error⟩

/-- Redirects are disabled unless selected explicitly. Cross-origin redirects strip
all caller headers, not just a guessed list of credential-bearing header names. -/
inductive RedirectPolicy where
  | disabled
  | sameOrigin (maximum : Nat := 4)
  | stripCrossOrigin (maximum : Nat := 4)
  deriving BEq, Repr, Inhabited

structure Config where
  maximumRequestBytes : Nat := 8 * 1024 * 1024
  maximumResponseBytes : Nat := 8 * 1024 * 1024
  maximumHeaderBytes : Nat := 65536
  timeoutMs : Nat := 30000
  maximumConnections : Nat := 16
  maximumIdleConnections : Nat := 4
  idleTimeoutMs : Nat := 30000
  redirects : RedirectPolicy := .disabled
  deriving Inhabited

abbrev BodySink := ByteArray → IO Unit

/-- An owned, single-use bounded upload producer. Its declared length must match
the produced bytes exactly. Empty chunks are rejected to avoid unbounded loops. -/
structure UploadBody where
  length : Nat
  next : IO (Option ByteArray)

/-- A complete response's metadata. Streaming bodies are delivered to the sink,
and `body` is empty in the returned response. Sink effects are not rolled back. -/
structure Client where
  send : Request → IO (Except Error Response)
  stream : Request → BodySink → IO (Except Error Response)
  /-- Absolute monotonic millisecond deadline, additionally capped by the client's
  configured timeout. Custom adapters must implement it or reject explicitly. -/
  sendBefore : Request → Nat → IO (Except Error Response) :=
    fun _ _ => pure (.error .unsupported)
  streamBefore : Request → Nat → BodySink → IO (Except Error Response) :=
    fun _ _ _ => pure (.error .unsupported)
  /-- Non-replayable uploads never follow redirects. Custom minimal client
  adapters may explicitly return unsupported; managed clients implement it. -/
  upload : Request → UploadBody → BodySink → IO (Except Error Response) :=
    fun _ _ _ => pure (.error .unsupported)
  /-- Stop admission, close idle transports, and wait for all active owners. -/
  close : IO Unit

end HttpLean
