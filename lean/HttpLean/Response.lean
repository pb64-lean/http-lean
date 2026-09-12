import HttpLean.Validation
import Std.Http.Data.Response

namespace HttpLean

def responseHead (status : Nat) (headers : List (String × String))
    (policy : Validation.ResponsePolicy := {}) : Except Validation.Error Std.Http.Response.Builder := do
  Validation.validateResponseHead status headers policy
  let some status := Std.Http.Status.ofCode none status.toUInt16 | throw .status
  let mut builder := Std.Http.Response.new.status status
  for (name, value) in headers do
    let some updated := builder.header? name value | throw .header
    builder := updated
  return builder

end HttpLean
