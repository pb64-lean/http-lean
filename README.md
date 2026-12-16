# http-lean

Bounded HTTP/1.1 clients and typed service application handlers for Lean 4.
The protocol parser, streaming server, socket runtime, TLS, DNS, and trust-store
implementations are reused from `Std.Http`, `http2-lean`, and `tls13-lean`.

## Public targets

| Bazel target | Import | Responsibilities |
| --- | --- | --- |
| `//:http_lean` | `HttpLean` | Validated requests, bounded decoder, managed pooling, redirect policy, typed routing, JSON, middleware |
| `//:transport` | `HttpLean.Transport` | TCP/verified HTTPS, optional client identity, accepted-socket TLS server adapter |

The core has no dependencies outside Lean/Std. Bazel owns release builds and
native transport linkage. Lake builds and tests the core by default and can
also typecheck the transport for editor use.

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

Requests support arbitrary HTTP token methods except CONNECT. TRACE requires
an empty body, including for uploads. `Client.send` uses
bounded replayable byte arrays. `Client.upload` instead streams a single-use
`UploadBody` with an exact declared length and bounded response sink; early EOF,
extra bytes, empty chunks and producer exceptions fail explicitly. Uploads never
follow redirects. The encoder checks raw method tokens, header names and
values before serialization. The transport generates Host and Content-Length.
The client rejects caller-supplied framing, Connection, Upgrade, Expect and
proxy authorization headers. Outbound `TE` fields, including `TE: trailers`,
return `Error.unsupportedHeader` because Std discards response trailers.
Both client and server accept only `chunked` as a transfer coding. This is
not an HTTP/2 client, proxy, tunnel, cookie jar, decompressor or WebSocket client;
the existing H2/WS libraries retain those protocol owners.

## Ownership, limits and redirects

- A connection is exclusively checked out for one request. Only fully framed
  responses with no unsolicited trailing bytes can return it to the origin's
  idle pool. Close-delimited bodies and all errors retire their connection.
  The pool checks `Connection.canReuse` on release and again at checkout.
  On checkout, `Connection.prepareReuse` also checks the exclusively owned
  transport under the new request's absolute deadline. Plain TCP polls without
  consuming bytes and permits reuse only if cancellation wins the race with
  the readiness callback. TLS completes partial records and checks for idle
  data. Unsolicited plaintext, peer closure and writer failures retire the
  connection before any new request is sent.
- Active and idle connection counts are bounded. Saturation returns `busy`
  immediately rather than introducing another hidden queue. Idle age is checked
  at checkout. `close` is idempotent, stops admission, closes idle connections,
  and waits for all active request owners and their cleanup.
- There are no automatic retries, even when a reused connection is stale.
  A failed send/read can already have caused a server-side effect.
- Header, request, and response bounds are explicit. Response bytes count
  cumulatively across redirects, including discarded redirect bodies. Zero
  response allowance permits bodyless responses. `maximumResponseBytes`
  defaults to 8 MiB. Raising it also allows larger HTTP chunks up to the
  remaining budget. `Client.stream` delivers partial chunks as data arrives.
- Redirects are disabled by default. `sameOrigin` stays on the canonical origin;
  `stripCrossOrigin` drops **all** caller headers across origins. HTTPS downgrade,
  userinfo, ambiguous Location, unsafe replay and cross-origin body replay are
  denied. Redirect resolution removes literal dot segments per RFC 3986 while
  preserving significant empty segments. 303 explicitly becomes a bodyless GET
  except for HEAD. Redirect loops exhaust finite fuel. Client identities forbid
  cross-origin redirect policy.
- Paths and queries in outbound URLs preserve their raw percent/form encoding.
  The encoded path and optional query share an 8,192-byte request-target limit,
  including separators. The 1,026-segment path limit accommodates a bucket and
  an object key containing 1,024 slashes, including consecutive slashes.
  Server request targets use Std's structured serialization and may change
  the original spelling. Avoid using them as raw-wire signing inputs.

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
same deadline between slices. The TLS writer also checks it at submission
and acknowledgement. TLS writer residency therefore stays bounded
independently of the configured body limit, including a maximum-size request
plus HTTP headers and TLS record overhead. Accepted TLS servers slice writes too.

One monotonic deadline covers admission, opening, sends, receives, sink callbacks,
and redirects. The client checks it after each receive and before each sink
callback, including multiple chunks from one read. DNS, TCP connects, native
writes and user callbacks can outlive a cooperative deadline. The TLS session
bounds its wait for a write acknowledgement and for writer shutdown, but a
submitted OS write can still finish later. Callers must allow time for cleanup
and treat an expired request as potentially submitted.

## Application layer

`Server.Path.literal`, `.segment`, `.nat`, `.append`, and `.map` build typed paths.
`Server.route` binds a method and a typed handler; routes must consume the entire
path. A router distinguishes 404 from 405 and produces an Allow header.

`Server.jsonBody` enforces an application byte limit, JSON content type, UTF-8,
JSON syntax, and `FromJson` validation. `Server.readBody` rejects incomplete or
malformed framing (400), timeouts and cancellation (408), and oversized
bodies (413) before JSON decoding. Std owns the wire response for framing
errors. Media type and schema failures return 415 and 422 respectively.
Error bodies omit parser diagnostics. `Server.json` uses `ToJson`. Application
responses retain a single supplied Content-Type and default to
`application/octet-stream` when omitted. Duplicate Content-Type fields fail
response validation.
Middleware wraps handlers outer-to-inner in array order. The default application
adapter catches exceptions and invalid response headers/statuses as a redacted
500. For TRACE requests, it returns 400 before calling the handler if the
body is nonempty, Content-Length is nonzero or Transfer-Encoding is present.
Incoming streaming bodies are consumed once.

`Server.serve` delegates listener/connection ownership to Std's HTTP server.
`Transport.serveTlsConnection` adapts an accepted socket after TLS. Its reader
queues one plaintext chunk at a time, capped at `max 1 http.maximumRecvSize`.
Cancelling the caller interrupts the handshake or aborts pending write
acknowledgements and stops the reader. TLS reader and writer faults cancel the
connection's handlers before the request stream closes. A failed reader also
reports its error to the accepted-socket owner. Each connection has an
independent cancellation context and a shutdown watcher joined on exit.
Locally generated fatal alerts get a bounded drain opportunity. Peer fatal
alerts suppress replies.

The caller owns admission and supplies a fresh `Tls.Server.Config`
per socket, including the typed signing key (e.g. `.ed25519 seed`), server
random, ephemeral keys and any required signing entropy. Supply fresh
`mlkemEntropy` to enable hybrid key exchange. The adapter sets ALPN to
`http/1.1` and refreshes `clientAuth.now` for each handshake, preserving the
caller's trust store, certificate requirements and cipher suites.
Capturing one `IdentityStore.snapshot` before client construction gives each
generation a coherent certificate/key pair.

## Development

Bazel uses the patched `lean4_upstream_std_http` toolchain from
[`rules_lean@1113dfd`](https://github.com/pb64-lean/rules_lean/tree/1113dfd84f3931edfe359710dc3bd3f4749d6307)
with [`http2-lean@c8d79e6`](https://github.com/pb64-lean/http2-lean/tree/c8d79e622a55e3fdcb30cdd6bff5a264872befb5)
and [`tls13-lean@025ec49`](https://github.com/pb64-lean/tls13-lean/tree/025ec49c68e3a6ef5f1745d3e3e52258b44a54c7).
The [root module](MODULE.bazel) and [downstream example](integration/downstream/MODULE.bazel)
pin the archive hashes and declare all three Nix patch inputs.

Use the same patched Lean 4.35.0 for Lake builds. The release
number in `lean-toolchain` alone does not select the Std.Http fixes for
request-stream errors, duplex handling and fragmented chunk metadata.
Run these checks from the repository root.

```sh
bazel build //... --lockfile_mode=error
bazel test //... --lockfile_mode=error --nocache_test_results --jobs=6
(cd integration/downstream && bazel test //... --lockfile_mode=error --nocache_test_results --jobs=6)
export PATH="$(bazel info output_base)/external/rules_lean++lean+lean4_toolchain/bin:$PATH"
lake build
lake build http_test
lake exe http_test
```

To typecheck the optional transport with Lake, run
`lake -R -K transport=true build HttpLeanTransport`. Use
`lake -R -K transport=true update` to regenerate the [manifest](lake-manifest.json)
with both transport pins. Lake caches configuration options, so use
`lake -R build` to switch back to the core.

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
