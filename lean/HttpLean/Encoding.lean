import Init

namespace HttpLean.Encoding

inductive Error where
  | malformedPercent | invalidUtf8
  deriving BEq, DecidableEq, Repr

private def digit (value : UInt8) : Char :=
  Char.ofNat (if value < 10 then value.toNat + 48 else value.toNat + 55)

private def hex (value : UInt8) : Option UInt8 :=
  if 48 ≤ value && value ≤ 57 then some (value - 48)
  else if 65 ≤ value && value ≤ 70 then some (value - 55)
  else if 97 ≤ value && value ≤ 102 then some (value - 87)
  else none

private def alphaNumeric (value : UInt8) : Bool :=
  (48 ≤ value && value ≤ 57) || (65 ≤ value && value ≤ 90) || (97 ≤ value && value ≤ 122)

private def encodeByte (form : Bool) (value : UInt8) : String :=
  if alphaNumeric value || [45, 46, 95].contains value ||
      (if form then value == 42 else value == 126) then
    String.singleton (Char.ofNat value.toNat)
  else if form && value == 32 then "+"
  else String.ofList ['%', digit (value / 16), digit (value % 16)]

def encodeComponent (value : String) : String :=
  value.toUTF8.data.foldl (fun text byte => text ++ encodeByte false byte) ""

def encodeQueryComponent (value : String) : String :=
  value.toUTF8.data.foldl (fun text byte => text ++ encodeByte true byte) ""

private def decodeBytes (form : Bool) : List UInt8 → List UInt8 → Except Error (List UInt8)
  | [], previous => .ok previous.reverse
  | 37 :: high :: low :: rest, previous => do
    let some high := hex high | throw .malformedPercent
    let some low := hex low | throw .malformedPercent
    decodeBytes form rest ((high * 16 + low) :: previous)
  | 37 :: _, _ => .error .malformedPercent
  | byte :: rest, previous =>
    decodeBytes form rest ((if form && byte == 43 then 32 else byte) :: previous)

private def decode (form : Bool) (value : String) : Except Error String := do
  let bytes ← decodeBytes form value.toUTF8.data.toList []
  let some decoded := String.fromUTF8? ⟨bytes.toArray⟩ | throw .invalidUtf8
  return decoded

def decodeComponent (value : String) : Except Error String := decode false value

def decodeQueryComponent (value : String) : Except Error String := decode true value

end HttpLean.Encoding
