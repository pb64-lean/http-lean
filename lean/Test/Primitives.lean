import HttpLean

namespace HttpLean.Test

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok left, .ok right => left == right
    | .error left, .error right => left == right
    | _, _ => false

private def check (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def encoding : IO Unit := do
  for value in ["", "azAZ09-._~*", "a b+c/d?e=f&g", "café", "日本語", "🙂", String.singleton (Char.ofNat 0)] do
    check (Encoding.decodeComponent (Encoding.encodeComponent value) == .ok value) "URI component round trip"
    check (Encoding.decodeQueryComponent (Encoding.encodeQueryComponent value) == .ok value) "form component round trip"
  check (Encoding.encodeComponent " ~*+" == "%20~%2A%2B") "URI component alphabet"
  check (Encoding.encodeQueryComponent " ~*+" == "+%7E*%2B") "form component alphabet"
  check (Encoding.decodeComponent "+%2b" == .ok "++") "URI plus remains literal"
  check (Encoding.decodeQueryComponent "+%2b" == .ok " +") "form plus handling"
  for malformed in ["%", "%2", "%xx", "%2G"] do
    check (Encoding.decodeComponent malformed == .error .malformedPercent) "malformed percent sequence"
  for malformed in ["%C0%AF", "%ED%A0%80", "%F4%90%80%80", "%FF", "%E2%82"] do
    check (Encoding.decodeComponent malformed == .error .invalidUtf8) "strict percent UTF-8 decoding"

private def validation : IO Unit := do
  check (Validation.token "X-Test_1" && !Validation.token "" && !Validation.token "a:b") "HTTP token syntax"
  check (Validation.headerValue "one\ttwo" && !Validation.headerValue "one\r\ntwo") "HTTP field value syntax"
  let headers := [("X-ID", "one"), ("x-id", "two")]
  check (Validation.values headers "x-ID" == ["one", "two"]) "case-insensitive header collection"
  check (Validation.single headers "x-id" == .error .duplicateHeader) "duplicate singleton rejected"
  check (Validation.single headers "missing" == .ok none) "absent singleton"
  check ((Validation.validateHeaders headers { singletons := ["x-id"] }) == .error .duplicateHeader) "configured singleton policy"
  check ((Validation.validateHeaders [("x", "é")] { maxBytes := some 7 }).isOk) "header byte boundary"
  check ((Validation.validateHeaders [("x", "é")] { maxBytes := some 6 }) == .error .headerLimit) "header UTF-8 byte limit"
  check ((Validation.validateHeaders headers { maxCount := some 1 }) == .error .headerLimit) "header count limit"
  check ((Validation.validateResponseHead 65536 [] { maxStatus := 100000 }) == .error .status) "status does not wrap"
  check ((Validation.validateResponseHead 200 [("Content-Length", "0")]) == .error .forbiddenHeader) "transport framing rejected"
  check ((Validation.validateResponseHead 200 [("Trailer", "x")] { forbiddenHeaders := ["TRAILER"] }) == .error .forbiddenHeader) "additional forbidden headers"
  for status in [204, 205, 304] do
    check ((Validation.validateResponseBody status 1) == .error .bodyNotAllowed) "bodyless response rejection"
  check ((Validation.validateResponseBody 200 4 { maxBodyBytes := some 3 }) == .error .bodyLimit) "response byte limit"
  check (!(HttpLean.responseHead 200 [("x", "a\nb")]).isOk) "response builder rejects injection"
  check ((HttpLean.responseHead 200 [("set-cookie", "a=1"), ("set-cookie", "b=2")]).isOk) "response builder accepts repeated permitted fields"

private def origins : IO Unit := do
  for value in ["http://localhost", "https://example.com:443", "http://[::1]:8080"] do
    check ((Url.parseOrigin value).isOk) "valid origin"
  for value in ["https://example.com/", "https://example.com?", "https://example.com#part",
      "https://user@example.com", "https://example.com:", "https://example.com:99999",
      "https://[broken", "https://", "file://example.com"] do
    check (!(Url.parseOrigin value).isOk) "origin-only syntax rejected"

private def longTargets : IO Unit := do
  let origin := "https://example.com"
  let key := String.ofList (List.replicate 300 'x') ++ "%2Fpart"
  let token := String.ofList (List.replicate 2048 'a') ++ "+%2b"
  let target := "/bucket/" ++ key ++ "?token=" ++ token
  let .ok uri := Url.parseInitial (origin ++ target) | throw (IO.userError "long URL")
  let .ok bytes := Protocol.renderRequest {} { url := uri.absoluteUri } uri
    | throw (IO.userError "long request target")
  check ((String.fromUTF8? bytes).any (·.startsWith ("GET " ++ target ++ " HTTP/1.1\r\n")))
    "long key and query retain exact wire spelling"
  for location in [uri.absoluteUri, target, "./" ++ key ++ "?token=" ++ token] do
    check (Url.resolveLocation uri location == .ok uri) "long redirect target"
  for suffix in ["%", "%FF", "\r\n", "?token=%ZZ"] do
    check (!(Url.parseInitial (origin ++ "/" ++ key ++ suffix)).isOk)
      "long URLs retain strict syntax and path UTF-8 checks"
  let path := "/" ++ String.ofList (List.replicate 8190 'x')
  let .ok exact := Url.parseInitial (origin ++ path ++ "?")
    | throw (IO.userError "8192-byte target")
  check ((Protocol.renderRequest {} { url := exact.absoluteUri } exact).isOk) "exact target budget"
  check (!(Url.parseInitial (exact.absoluteUri ++ "x")).isOk) "combined path and query limit"
  check (!(Url.resolveLocation exact "?x").isOk) "combined redirect target limit"
  let slashes := "/bucket/" ++ String.ofList (List.replicate 1024 '/')
  let .ok bucket := Url.parseInitial (origin ++ slashes)
    | throw (IO.userError "1,024-slash object key")
  let .ok bytes := Protocol.renderRequest {} { url := bucket.absoluteUri } bucket
    | throw (IO.userError "1,026-segment request target")
  check ((String.fromUTF8? bytes).any (·.startsWith ("GET " ++ slashes ++ " HTTP/1.1\r\n")))
    "1,024-slash key retains every empty segment"
  check (Url.resolveLocation uri slashes == .ok bucket) "1,026-segment redirect target"
  let overflow := slashes ++ "/"
  check (!(Url.parseInitial (origin ++ overflow)).isOk && !Url.validRequestTarget overflow &&
    !(Url.resolveLocation uri overflow).isOk) "1,027 segments exceed the shared path limit"

private def bodies : IO Unit := do
  let chunks ← IO.mkRef ([.ok (some "ab".toUTF8), .ok (some ByteArray.empty),
    .ok (some "cd".toUTF8), .ok none] : List (Except String (Option ByteArray)))
  let receive : IO (Except String (Option ByteArray)) :=
    chunks.modifyGet fun chunks => (chunks.headD (.error "unexpected read"), chunks.drop 1)
  check ((← Body.readBounded receive 4) == .ok "abcd".toUTF8) "body accepts exact limit and empty chunks"
  chunks.set [.ok (some "abcd".toUTF8), .ok none]
  check ((← Body.readBounded receive 3) == .error .limit) "body rejects oversized chunk"
  check ((← chunks.get).length == 1) "oversized body stops reading"
  chunks.set [.ok (some "ab".toUTF8), .error "cancelled", .ok none]
  check ((← Body.readBounded receive 4) == .error (.receive "cancelled")) "receive failure cannot become truncated success"
  check ((← chunks.get).length == 1) "receive failure stops reading"
  chunks.set [.ok none]
  check ((← Body.readBounded receive 0) == .ok ByteArray.empty) "empty body permits zero limit"

def primitives : IO Unit := do
  encoding
  validation
  origins
  longTargets
  bodies

end HttpLean.Test
