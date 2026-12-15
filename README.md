# http-lean

Bounded HTTP/1.1 clients and typed service application handlers for Lean 4.
The protocol parser, streaming server, socket runtime, TLS, DNS, and trust-store
implementations are reused from `Std.Http`, `http2-lean`, and `tls13-lean`.

## Public targets

| Bazel target | Import | Responsibilities |
| --- | --- | --- |
| `//:http_lean` | `HttpLean` | Validated requests, bounded decoder, managed pooling, redirect policy, typed routing, JSON, middleware |
| `//:transport` | `HttpLean.Transport` | TCP/verified HTTPS, optional client identity, accepted-socket TLS server adapter |

The core has no dependencies outside Lean/Std. Bazel owns release builds; Lake
builds/tests the transport-independent core and supplies its editor model.

```lean
import HttpLean.Transport

def fetch : IO (Except HttpLean.Error HttpLean.Response) := do
  let client ← HttpLean.Transport.create {
    client := { maximumResponseBytes := 1048576, timeoutMs := 5000 }
  }
  try client.send { url := "https://example.com/", method := "GET" }
  finally client.close
```

`Client.send` collects a bounded binary body. `Client.stream request sink`
delivers incremental binary chunks with backpressure: the next receive does not
start until the sink returns. It returns metadata with an empty body. A failed
sink or protocol can leave partial sink effects; use a temporary destination and
publish only after success when atomic application effects are required.

Requests support arbitrary HTTP token methods except CONNECT. `Client.send` uses
bounded replayable byte arrays. `Client.upload` instead streams a single-use
`UploadBody` with an exact declared length and bounded response sink; early EOF,
extra bytes, empty chunks and producer exceptions fail explicitly. Uploads never
follow redirects. The transport generates Host and Content-Length. User
framing, Upgrade, Expect and proxy authorization headers are rejected. This is
not an HTTP/2 client, proxy, tunnel, cookie jar, decompressor or WebSocket client;
the existing H2/WS libraries retain those protocol owners.

## Ownership, limits and redirects

- A connection is exclusively checked out for one request. Only fully framed
  responses with no unsolicited trailing bytes can return it to the origin's
  idle pool. Close-delimited bodies and all errors retire their connection.
  The pool checks `Connection.canReuse` on release and again at checkout.
  This retires connections that received `close_notify` with the last bytes
  of a response or whose TLS writer failed while idle.
- Active and idle connection counts are bounded. Saturation returns `busy`
  immediately rather than introducing another hidden queue. Idle age is checked
  at checkout. `close` is idempotent, stops admission, closes idle connections,
  and waits for all active request owners and their cleanup.
- There are no automatic retries, even when a reused connection is stale.
  A failed send/read can already have caused a server-side effect.
- Header, request, and response bounds are explicit. Response bytes count
  cumulatively across redirects, including discarded redirect bodies. Zero
  response allowance permits bodyless responses.
- Redirects are disabled by default. `sameOrigin` stays on the canonical origin;
  `stripCrossOrigin` drops **all** caller headers across origins. HTTPS downgrade,
  userinfo, ambiguous Location, unsafe replay and cross-origin body replay are
  denied. 303 explicitly becomes a bodyless GET except for HEAD. Redirect loops
  exhaust finite fuel. Client identities forbid cross-origin redirect policy.
- Paths and queries in outbound URLs preserve their raw percent/form encoding.
  Server request targets are Std's structured serialization, **not** a raw-wire
  signing input.

The redirect constructor has kernel-checked contracts:
`Client.redirectRequest_target` identifies the resolved Location target;
`redirectRequest_safeMethod` restricts successful results to GET or HEAD;
`redirectRequest_crossOrigin` proves that foreign targets receive no caller
headers or body; and `redirectRequest_sameOrigin` proves origin preservation
under same-origin policy. The origin key includes scheme, lower-case host, and
effective port. These proofs cover request construction. URI parsing and TLS
authentication retain their own contracts. The core assurance target pins the
theorem statements and checks their axiom closure.

## HTTPS and TLS 1.3

The client offers only `http/1.1` over ALPN. It accepts a server that omits
ALPN and rejects any other selection. Before sending client credentials, the
TLS engine checks the certificate chain and the URL host against a DNS or IP
subjectAltName. Only valid DNS names go into SNI. Supply `trustAnchorsPEM` to
select explicit roots or leave it unset to use `Http2.TrustAnchors.load`.

The client offers AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305. Its first
key shares include X25519MLKEM768, X25519 and P-256. The TLS session handles
HelloRetryRequest and key updates. The HTTP/1.1 client rejects application
data or `close_notify` received with the handshake before its first request.
When a response needs EOF for framing,
only an authenticated `close_notify` completes it. The transport delivers any
final plaintext first and reports a bare TCP EOF as a protocol error.

## Deadline support boundary

`sendBefore request deadlineMs` and `streamBefore request deadlineMs sink` accept
an absolute monotonic deadline and use the earlier of it and `now + timeoutMs`.
They share the same managed connection pool as `send`/`stream`. This lets retry
owners carry one operation deadline across attempts; an expired deadline opens
no connection. Minimal injected clients may explicitly return `unsupported`.

Native sends are split into acknowledged slices of at most 16 KiB, checking the
same deadline between slices. TLS writer residency therefore stays bounded
independently of the configured body limit, including a maximum-size request
plus HTTP headers and TLS record overhead. Accepted TLS servers slice writes too.

One monotonic deadline covers admission, opening, sends, receives, sink callbacks,
and redirects. Receive selectors and TLS handshake receive waits are actively
timed. Timer handles are retained and joined; no background timeout loser keeps
running application work. The pinned native Lean runtime does **not** provide
hard cancellation of every DNS/connect/send operation, and a user sink can block.
Those operations remain owned and are awaited; overdue results become `timeout`
before another effect starts. Thus `timeoutMs` is a cooperative operation budget,
not a hard bound on wall-clock return or shutdown. TLS writer retirement inherits
the documented native in-flight-send limitations of `http2-lean`.

## Application layer

`Server.Path.literal`, `.segment`, `.nat`, `.append`, and `.map` build typed paths.
`Server.route` binds a method and a typed handler; routes must consume the entire
path. A router distinguishes 404 from 405 and produces an Allow header.

`Server.jsonBody` enforces an application byte limit, JSON content type, UTF-8,
JSON syntax, and `FromJson` validation. It returns a response boundary (415, 413,
400, or 422) without exposing parser diagnostics. `Server.json` uses `ToJson`.
Middleware wraps handlers outer-to-inner in array order. The default application
adapter catches exceptions and invalid response headers/statuses as a redacted
500. Incoming streaming bodies are consumed once.

`Server.serve` delegates listener/connection ownership to Std's HTTP server.
`Transport.serveTlsConnection` adapts an accepted socket after TLS. Its reader
queues one plaintext chunk at a time, capped at `max 1 http.maximumRecvSize`.
Cancelling the caller interrupts the handshake or aborts pending write
acknowledgements and stops the reader. TLS reader and writer faults cancel the
connection's handlers before the request stream closes. A failed reader also
reports its error to the accepted-socket owner.

The caller owns admission and supplies a fresh `Tls.Server.Config`
per socket, including the typed signing key (e.g. `.ed25519 seed`), server
random, ephemeral keys and any required signing entropy. Supply fresh
`mlkemEntropy` to enable hybrid key exchange. The adapter sets ALPN to
`http/1.1` and refreshes `clientAuth.now` for each handshake, preserving the
caller's trust store, certificate requirements and cipher suites.
Capturing one `IdentityStore.snapshot` before client construction gives each
generation a coherent certificate/key pair.

## Development

Bazel uses Lean 4.35.0 and fetches the pinned public archives for `rules_lean`,
`http2-lean`, and `tls13-lean`. Lake uses the same Lean release for the core.
Run these checks from the repository root.

```sh
bazel build //... --lockfile_mode=error
bazel test //... --lockfile_mode=error
(cd integration/downstream && bazel test //... --lockfile_mode=error)
lake build
lake build http_test
lake exe http_test
```

Network integration uses Python's independent HTTP server/OpenSSL TLS stack and
short-lived generated Ed25519 test credentials. It covers verified HTTPS PUT,
DELETE/reuse, native HTTP server JSON POST/HEAD/reuse, and bounded stalled
receives. Native TLS tests exercise mutual authentication, AES-GCM, hybrid key
exchange, HelloRetryRequest, ALPN omission and rejection, coalesced shutdown,
truncation and record authentication failures. Unit tests exercise fragmented,
chunked, bodyless, HEAD, informational and malformed framing, cumulative limits,
credential stripping, ownership/admission/close races, typed routes, middleware,
and JSON boundaries. No live internet endpoint is required.

Experimental software: passing tests does not establish production or security
qualification. HTTPS currently inherits the suite's TLS 1.3 interoperability
profile. Application identity mapping, revocation, SSRF destination restrictions,
request authorization, and application retry/idempotency policy remain explicit
consumer responsibilities.

Released under Apache-2.0.
