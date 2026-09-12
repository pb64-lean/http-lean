import Init

namespace HttpLean.Validation

inductive Error where
  | token | header | duplicateHeader | headerLimit | status | forbiddenHeader
  | bodyNotAllowed | bodyLimit
  deriving BEq, DecidableEq, Repr

def token (text : String) : Bool :=
  !text.isEmpty && text.toList.all (fun char =>
    ('a' ≤ char && char ≤ 'z') || ('A' ≤ char && char ≤ 'Z') ||
    ('0' ≤ char && char ≤ '9') || "!#$%&'*+-.^_`|~".contains char)

def headerValue (text : String) : Bool :=
  text.toList.all (fun char => char == '\t' || (char.toNat ≥ 32 && char.toNat != 127))

def values (headers : List (String × String)) (name : String) : List String :=
  headers.filterMap fun (key, value) => if key.toLower == name.toLower then some value else none

def single (headers : List (String × String)) (name : String) : Except Error (Option String) :=
  match values headers name with
  | [] => .ok none
  | [value] => .ok (some value)
  | _ => .error .duplicateHeader

structure HeadersPolicy where
  maxCount : Option Nat := none
  maxBytes : Option Nat := none
  singletons : List String := []
  deriving BEq, DecidableEq, Repr

def validateHeaders (headers : List (String × String)) (policy : HeadersPolicy := {}) : Except Error Unit := do
  if policy.maxCount.any (headers.length > ·) || policy.maxBytes.any (fun maximum =>
      headers.foldl (fun total (name, value) => total + name.utf8ByteSize + value.utf8ByteSize + 4) 0 > maximum) then
    throw .headerLimit
  unless headers.all (fun (name, value) => token name && headerValue value) do throw .header
  for name in policy.singletons do
    let _ ← single headers name

structure ResponsePolicy where
  headers : HeadersPolicy := {}
  forbiddenHeaders : List String := ["content-length", "transfer-encoding", "connection", "upgrade"]
  bodylessStatuses : List Nat := [204, 205, 304]
  minStatus : Nat := 200
  maxStatus : Nat := 599
  maxBodyBytes : Option Nat := none
  deriving BEq, DecidableEq, Repr

def validateResponseHead (status : Nat) (headers : List (String × String))
    (policy : ResponsePolicy := {}) : Except Error Unit := do
  unless status ≥ policy.minStatus && status ≤ policy.maxStatus && status ≤ 65535 do throw .status
  validateHeaders headers policy.headers
  for (name, _) in headers do
    if policy.forbiddenHeaders.any (·.toLower == name.toLower) then throw .forbiddenHeader

def validateResponseBody (status size : Nat) (policy : ResponsePolicy := {}) : Except Error Unit := do
  if policy.maxBodyBytes.any (size > ·) then throw .bodyLimit
  if policy.bodylessStatuses.contains status && size != 0 then throw .bodyNotAllowed

end HttpLean.Validation
