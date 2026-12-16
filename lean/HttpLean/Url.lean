import Std.Http.Data.URI

/-!
# HTTP URI and redirect resolution

This pure boundary retains the encoded path and query spellings that an HTTP
request must send.  In particular, `none` and `some ""` are distinct query
states, so `/path` and `/path?` cannot collapse through `Std.Http.URI.Query`.
Fragments are accepted as URI syntax but never enter the request target.
-/

namespace HttpLean.Url

inductive Scheme where
  | http
  | https
deriving BEq, DecidableEq, Repr

namespace Scheme

def text : Scheme → String
  | .http => "http"
  | .https => "https"

def defaultPort : Scheme → UInt16
  | .http => 80
  | .https => 443

def useTls : Scheme → Bool
  | .http => false
  | .https => true

end Scheme

inductive ParseError where
  | unsupportedScheme
  | invalidUri
  | invalidPathUtf8
  | missingAuthority
  | userInfoNotAllowed
  | emptyPort
deriving BEq, DecidableEq, Repr

/--
One refined transport URI with exact raw path/query spelling. Host, authority,
ports and percent encoding are validated by Std.Http's URI implementation.
-/
structure Uri where
  private mk ::
  scheme : Scheme
  host : Std.Http.URI.Host
  explicitPort : Option UInt16
  encodedPath : String
  encodedQuery : Option String
deriving BEq, Repr

namespace Uri

def effectivePort (uri : Uri) : UInt16 :=
  uri.explicitPort.getD uri.scheme.defaultPort

def authority (uri : Uri) : String :=
  let host := toString uri.host
  match uri.explicitPort with
  | none => host
  | some port => host ++ ":" ++ toString port

def requestPath (uri : Uri) : String :=
  if uri.encodedPath.isEmpty then "/" else uri.encodedPath

/-- Exact origin-form bytes to place after the HTTP method. -/
def requestTarget (uri : Uri) : String :=
  uri.requestPath ++ (uri.encodedQuery.map ("?" ++ ·)).getD ""

/-- Canonical transport spelling with the exact encoded path/query suffix. -/
def absoluteUri (uri : Uri) : String :=
  uri.scheme.text ++ "://" ++ uri.authority ++ uri.encodedPath ++
    (uri.encodedQuery.map ("?" ++ ·)).getD ""

end Uri

-- A single encoded object key may span the path budget. Use the same Std
-- limits for absolute URLs, relative redirects and the final wire target.
private def maximumTargetBytes := 8192

private def uriConfig : Std.Http.URI.Config := {
  -- One bucket segment plus up to 1,025 key segments (1,024 slashes).
  maxPathSegments := 1026
  maxSegmentLength := maximumTargetBytes
  maxTotalPathLength := maximumTargetBytes
  maxQueryLength := maximumTargetBytes
}

private def parseFully? (parser : Std.Internal.Parsec.ByteArray.Parser α) (input : String) :
    Option α :=
  (parser <* Std.Internal.Parsec.eof).run input.toUTF8 |>.toOption

/-- Check the origin-form target, including the combined path and query budget. -/
def validRequestTarget (target : String) : Bool :=
  target.utf8ByteSize <= maximumTargetBytes &&
    match parseFully? (Std.Http.URI.Parser.parseRequestTarget uriConfig) target with
    | some (.originForm _ _) => true
    | _ => false

private def splitOnce (separator value : String) : String × Option String :=
  match value.splitOn separator with
  | [] => (value, none)
  | [only] => (only, none)
  | first :: rest => (first, some (String.intercalate separator rest))

private def rawPathAndQuery
    (schemePrefix input : String) : String × Option String :=
  let afterScheme := (input.drop schemePrefix.length).toString
  let (withoutFragment, _) := splitOnce "#" afterScheme
  let (hierarchy, query) := splitOnce "?" withoutFragment
  match hierarchy.splitOn "/" with
  | [] => ("", query)
  | _authority :: [] => ("", query)
  | _authority :: path =>
      ("/" ++ String.intercalate "/" path, query)

private def parsedScheme
    (input : String) (strictSpelling : Bool) :
    Except ParseError (Scheme × String) :=
  let httpPrefix := (input.take "http://".length).toString
  let httpsPrefix := (input.take "https://".length).toString
  if input.startsWith "http://" ||
      (!strictSpelling && httpPrefix.toLower == "http://") then
    .ok (.http, "http://")
  else if input.startsWith "https://" ||
      (!strictSpelling && httpsPrefix.toLower == "https://") then
    .ok (.https, "https://")
  else
    .error .unsupportedScheme

private def explicitPort : Std.Http.URI.Port → Except ParseError (Option UInt16)
  | .omitted => .ok none
  | .empty => .error .emptyPort
  | .value port => .ok (some port)

/--
Decode each already-bounded parsed path segment exactly once. Invalid UTF-8
percent bytes are rejected instead of being replaced or retained ambiguously.
-/
private def decodedPath? (path : Std.Http.URI.Path) : Option String := do
  let segments ← path.segments.mapM fun segment => segment.decode
  let body := String.intercalate "/" segments.toList
  pure <| if path.absolute then "/" ++ body else body

/-- RFC 3986 §5.2.4 replaces a final `/.` or `/..` with a slash. Keep that
empty segment even if the previous segment is itself empty. Std already
preserves ordinary empty segments and compares dots before percent decoding. -/
private def removeDotSegments (path : Std.Http.URI.Path) : String :=
  match path.segments.back?.map toString with
  | some "." | some ".." => toString (path.normalize.append "")
  | _ => toString path.normalize

private def parseAbsolute
    (input : String)
    (initial : Bool) :
    Except ParseError Uri := do
  let (scheme, schemePrefix) ← parsedScheme input initial
  let parsed ← match parseFully? (Std.Http.URI.Parser.parseURI uriConfig) input with
    | some uri => pure uri
    | none => throw .invalidUri
  let authority ← match parsed.authority with
    | some authority => pure authority
    | none => throw .missingAuthority
  if authority.userInfo.isSome then
    throw .userInfoNotAllowed
  let port ← explicitPort authority.port
  let (encodedPath, encodedQuery) := rawPathAndQuery schemePrefix input
  let _ ← match decodedPath? parsed.path with
    | some path => pure path
    | none => throw .invalidPathUtf8
  let uri : Uri := {
    scheme
    host := authority.host
    explicitPort := port
    encodedPath
    encodedQuery
  }
  if uri.requestTarget.utf8ByteSize > maximumTargetBytes then throw .invalidUri
  if initial then return uri
  pure { uri with encodedPath := removeDotSegments parsed.path }

/-- Parse an exact lower-case `http://` or `https://` initial URI. -/
def parseInitial (input : String) : Except ParseError Uri := do
  parseAbsolute input true

def parseOrigin (input : String) : Except ParseError Uri := do
  if input.contains '#' then throw .invalidUri
  let uri ← parseInitial input
  unless uri.encodedPath.isEmpty && uri.encodedQuery.isNone do throw .invalidUri
  return uri

inductive ResolveError where
  | invalidLocation
  | parse (cause : ParseError)
  | insecureDowngrade
deriving BEq, DecidableEq, Repr

private def asciiAlpha (character : Char) : Bool :=
  ('a' ≤ character && character ≤ 'z') ||
    ('A' ≤ character && character ≤ 'Z')

private def schemeCharacter (character : Char) : Bool :=
  asciiAlpha character || ('0' ≤ character && character ≤ '9') ||
    character == '+' || character == '-' || character == '.'

/-- Return an RFC-3986 scheme prefix only when it occurs in the first segment. -/
private def rawScheme? (value : String) : Option String :=
  match value.splitOn ":" with
  | [] | [_] => none
  | first :: _ =>
      let beforeDelimiter := String.ofList <|
        value.toList.takeWhile fun character =>
          character != '/' && character != '?' && character != '#'
      if !beforeDelimiter.contains ":" then none
      else match first.toList with
        | [] => none
        | head :: tail =>
            if asciiAlpha head && tail.all schemeCharacter then some first else none

private def referenceParts (location : String) : String × Option String :=
  let (withoutFragment, _) := splitOnce "#" location
  splitOnce "?" withoutFragment

private def validateRelativeReference (location : String) : Bool :=
  let candidate := if location.startsWith "/" then
      "http://relative.invalid" ++ location
    else
      "http://relative.invalid/" ++ location
  (parseFully? (Std.Http.URI.Parser.parseURI uriConfig) candidate).isSome

private def normalizeAbsolutePath (path : String) : Option String := do
  let parsed ← parseFully? (Std.Http.URI.Parser.parsePath uriConfig true true) path
  if !parsed.absolute then none else
  let _ ← decodedPath? parsed
  some (removeDotSegments parsed)

private def mergeRelativePath (base relative : String) : Option String :=
  let base := if base.isEmpty then "/" else base
  let directory := match base.splitOn "/" with
    | [] => "/"
    | components =>
        String.intercalate "/" components.dropLast ++ "/"
  normalizeAbsolutePath (directory ++ relative)

private def parseRedirectAbsolute
    (current : Uri) (location : String) : Except ResolveError Uri := do
  let target ← match parseAbsolute location false with
    | .ok target => pure target
    | .error cause => throw (.parse cause)
  if current.scheme == .https && target.scheme == .http then
    throw .insecureDowngrade
  pure target

/-- Resolve one absolute, scheme-relative, absolute-path, or relative Location. -/
def resolveLocation (current : Uri) (location : String) : Except ResolveError Uri := do
  match rawScheme? location with
  | some _ => parseRedirectAbsolute current location
  | none =>
      if location.startsWith "//" then
        parseRedirectAbsolute current (current.scheme.text ++ ":" ++ location)
      else if !validateRelativeReference location then
        throw .invalidLocation
      else
        let (path, query) := referenceParts location
        let (encodedPath, encodedQuery) ← if path.isEmpty then
          pure (current.encodedPath, query.orElse fun _ => current.encodedQuery)
        else if path.startsWith "/" then
          match normalizeAbsolutePath path with
          | some normalized => pure (normalized, query)
          | none => throw .invalidLocation
        else
          match mergeRelativePath current.encodedPath path with
          | some normalized => pure (normalized, query)
          | none => throw .invalidLocation
        let target := { current with encodedPath, encodedQuery }
        if target.requestTarget.utf8ByteSize > maximumTargetBytes then throw .invalidLocation
        pure target


end HttpLean.Url
