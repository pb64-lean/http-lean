import Lake
open Lake DSL

package «http-lean» where
  version := v!"0.1.0"
  description := "Bounded HTTP clients and typed application handlers for Lean"
  license := "Apache-2.0"

@[default_target]
lean_lib HttpLean where
  srcDir := "lean"
  roots := #[`HttpLean]

lean_lib HttpLeanTests where
  srcDir := "lean"
  roots := #[`Test.Primitives]

lean_exe http_test where
  srcDir := "lean"
  root := `Test.Main
