# Working in http-lean

Preserve the transport-independent core and explicit optional network target.
Reuse Std.Http framing and the suite's TLS/HTTP2/WS owners; do not add another HTTP
parser or silently weaken certificate/hostname verification. Never retry an
ambiguous operation automatically. Keep request ownership, cumulative byte limits,
credential policy and cooperative native cancellation limitations explicit.

Before committing, run Bazel build/test for all targets with the documented local
overrides while sibling APIs remain unpublished, strict lockfile verification,
the downstream core consumer, and `lake build http_test && lake exe http_test`.
Protocol faults, deadlines, shutdown and redirect changes require regression tests.
Keep only tested, intentional source and generated lockfiles in commits.
