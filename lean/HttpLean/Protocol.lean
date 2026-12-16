import HttpLean.Types
import HttpLean.Url
import HttpLean.Validation

namespace HttpLean.Protocol

open Std.Http.Protocol.H1

/-- Std handles chunk framing. No other transfer coding can be decoded
before handing bytes to the application or response sink. -/
def supportedTransferEncoding (headers : Std.Http.Headers) : Bool :=
  match headers.getAll? .transferEncoding with
  | none => true
  | some #[value] => value.is "chunked"
  | some _ => false

/-- Token methods except CONNECT are supported. Tunnels/upgrades stay in the
existing HTTP/2 and WebSocket libraries, which own those protocol transitions. -/
def renderHead (config : Config) (request : Request) (url : Url.Uri) (bodyLength : Nat) :
    Except Error ByteArray := do
  if !Validation.token request.method || request.method == "CONNECT" ||
      (request.method == "TRACE" && bodyLength != 0) then
    throw .invalidMethod
  if bodyLength > config.maximumRequestBytes then throw .requestTooLarge
  unless Url.validRequestTarget url.requestTarget do throw .invalidUrl
  let mut lines := ""
  let mut size := 0
  let mut hasConnection := false
  for (name, value) in request.headers do
    -- Validate the exact wire strings before Std trims any boundary whitespace.
    if !Validation.token name || !Validation.headerValue value then throw .invalidHeader
    if (Std.Http.Header.Value.ofString? value).isNone then throw .invalidHeader
    match name.toLower with
    -- Std discards trailers, so the client cannot advertise support for them.
    | "te" => throw .unsupportedHeader
    -- Report unsupported TE even when its Connection option appears first.
    | "connection" => hasConnection := true
    | "host" | "content-length" | "transfer-encoding" | "upgrade" | "expect" | "trailer"
    | "proxy-authorization" => throw .invalidHeader
    | _ => pure ()
    size := size + name.toUTF8.size + value.toUTF8.size + 4
    if size > config.maximumHeaderBytes then throw .invalidHeader
    lines := lines ++ name ++ ": " ++ value ++ "\r\n"
  if hasConnection then throw .invalidHeader
  let headers := "Host: " ++ url.authority ++ "\r\nContent-Length: " ++ toString bodyLength ++
    "\r\n" ++ lines ++ "\r\n"
  if headers.toUTF8.size > config.maximumHeaderBytes then throw .invalidHeader
  pure (request.method ++ " " ++ url.requestTarget ++ " HTTP/1.1\r\n" ++ headers).toUTF8

def renderRequest (config : Config) (request : Request) (url : Url.Uri) :
    Except Error ByteArray := do
  pure ((← renderHead config request url request.body.size) ++ request.body)

/-- The body is drained after every feed. Retained memory is bounded by one
transport chunk plus Std's bounded header/framing lookahead. -/
structure Decoder where
  private machine : Machine .sending
  private head : Option Std.Http.Response.Head := none
  private chunks : Array ByteArray := #[]
  private bytes : Nat := 0
  private maximum : Nat

def Decoder.create (config : Config) (method : String) (maximum : Nat) : Decoder := {
  maximum
  machine := {
    reader := { state := .needStartLine }
    writer := {
      state := .closed
      -- Extension methods use ordinary response framing. Std handles HEAD specially.
      messageHead := { method := (Std.Http.Method.ofString? method).getD .get, version := .v11 }
    }
    config := {
      maxMessages := 2
      maxHeaderBytes := config.maximumHeaderBytes
      -- Std streams partial chunk data. Its independent chunk-size ceiling
      -- must track the remaining response budget even above the default 8 MiB.
      maxChunkSize := maximum
      maxBodySize := maximum
      enableKeepAlive := true
      agentName := none
    }
  }
}

private def checkMachine (machine : Machine .sending) : Except Error Unit :=
  match machine.error with
  | some .entityTooLarge => .error .responseTooLarge
  | some _ => .error .protocol
  | none => .ok ()

private partial def drain (decoder : Decoder) : Except Error Decoder := do
  let (machine, chunk?) := decoder.machine.pullBody
  checkMachine machine
  let decoder := { decoder with machine }
  match chunk? with
  | none => pure decoder
  | some chunk =>
      let bytes := decoder.bytes + chunk.chunk.data.size
      if bytes > decoder.maximum then throw .responseTooLarge
      let decoder := { decoder with bytes, chunks := decoder.chunks.push chunk.chunk.data }
      if chunk.final then pure decoder else drain decoder

private partial def advance (decoder : Decoder) : Except Error Decoder := do
  let (machine, step) := decoder.machine.step
  checkMachine machine
  if !step.output.isEmpty then throw .protocol
  let mut decoder := { decoder with machine }
  let mut informational := false
  for event in step.events do
    match event with
    | .endHeaders head =>
        unless supportedTransferEncoding head.headers do throw .protocol
        if head.status.toCode == 101 then throw .protocol
        if head.status.isInformational then
          informational := true
        else
          if decoder.head.isSome then throw .protocol
          decoder := { decoder with head := some head }
    | .failed .entityTooLarge => throw .responseTooLarge
    | .failed _ => throw .protocol
    | _ => pure ()
  decoder ← drain decoder
  -- Std resets to needStartLine after each 1xx. Only repeat on actual
  -- progress so a partial next status line waits for another feed.
  if decoder.machine.canPullBodyNow || (informational && !decoder.machine.reader.input.atEnd) then
    advance decoder
  else pure decoder

def Decoder.feed (decoder : Decoder) (bytes : ByteArray) : Except Error Decoder :=
  advance { decoder with machine := decoder.machine.feed bytes }

def Decoder.finish (decoder : Decoder) : Except Error Decoder := do
  let decoder ← advance { decoder with machine := decoder.machine.noMoreInput }
  if !(decoder.machine.isReaderComplete || decoder.machine.isReaderClosed) || decoder.head.isNone then
    throw .protocol
  pure decoder

def Decoder.takeChunks (decoder : Decoder) : Array ByteArray × Decoder :=
  (decoder.chunks, { decoder with chunks := #[] })

def Decoder.status? (decoder : Decoder) : Option Nat :=
  decoder.head.map (·.status.toCode.toNat)

def Decoder.completed? (decoder : Decoder) : Except Error (Option (Response × Bool)) := do
  checkMachine decoder.machine
  unless decoder.machine.isReaderComplete || decoder.machine.isReaderClosed do return none
  let some head := decoder.head | return none
  if decoder.machine.reader.input.remainingBytes != 0 then throw .protocol
  -- Std's HTTP/1.0 keep-alive check looks for keep-alive alone. A close
  -- option in any Connection field takes precedence (RFC 9112 §9.3).
  let close := (head.headers.getAll? .connection).any fun values =>
    values.any fun value => (Std.Http.Header.Connection.parse value).any (·.shouldClose)
  pure <| some ({
    status := head.status.toCode.toNat
    headers := head.headers.toArray.map fun (name, value) => (toString name, toString value)
  }, decoder.machine.keepAlive && !close && !decoder.machine.reader.noMoreInput)

end HttpLean.Protocol
