import Init

namespace HttpLean.Body

inductive ReadError (ε : Type) where
  | limit
  | receive (error : ε)
  deriving BEq, Repr, Inhabited

partial def readBounded [Monad m] (receive : m (Except ε (Option ByteArray))) (maximum : Nat) :
    m (Except (ReadError ε) ByteArray) := do
  let rec loop (bytes : ByteArray) : m (Except (ReadError ε) ByteArray) := do
    match ← receive with
    | .error error => return .error (.receive error)
    | .ok none => return .ok bytes
    | .ok (some chunk) =>
      if bytes.size + chunk.size > maximum then return .error .limit
      loop (bytes ++ chunk)
  loop ByteArray.empty

end HttpLean.Body
