import Lake
open Lake DSL

package «http-lean» where
  version := v!"0.1.0"
  description := "Bounded HTTP clients and typed application handlers for Lean"
  license := "Apache-2.0"

-- Keep the default core build free of native transport dependencies.
meta if get_config? transport == some "true" then do
  require «tls13-lean» from git
    "https://github.com/pb64-lean/tls13-lean.git" @ "025ec49c68e3a6ef5f1745d3e3e52258b44a54c7"
  require «http2-lean» from git
    "https://github.com/pb64-lean/http2-lean.git" @ "c8d79e622a55e3fdcb30cdd6bff5a264872befb5"

  lean_lib HttpLeanTransport where
    srcDir := "lean"
    roots := #[`HttpLean.Transport]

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
