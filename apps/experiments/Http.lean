import experiments.Engine
import Std.Http

/-! HTTP framing and connection ownership belong to `Std.Http`. This module
converts bounded JSON requests to the experiment application's operations. -/

namespace Experiments.Http

open Lean Std.Async

/-- A parsed origin or absolute request target, with decoded query parameters.
Duplicate query names and decoded path separators are refused. -/
def parseTarget (source : String) : Except String (String × List (String × String)) := do
  let some target := Std.Http.RequestTarget.parse? source | throw "invalid request target"
  match target with
  | .originForm .. | .absoluteForm .. => pure ()
  | _ => throw "unsupported request target"
  let segments ← target.path.segments.toList.mapM fun segment =>
    match segment.decode with
    | some value =>
      if value.contains '/' || value.contains '\x00' then .error "invalid path segment"
      else .ok value
    | none => .error "invalid path encoding"
  let mut query : List (String × String) := []
  for (name, value) in target.query.toArray do
    let some name := name.decode | throw "invalid query encoding"
    let value ← match value with
      | none => pure ""
      | some value => match value.decode with
        | some value => pure value
        | none => throw "invalid query encoding"
    if query.any (fun pair => pair.1 == name) then throw "duplicate query parameter"
    query := query ++ [(name, value)]
  return ("/" ++ String.intercalate "/" segments, query)

/-- Compares the lengths and every UTF-8 byte. For a given pair of lengths
the loop does the same work regardless of where the keys differ. -/
def constantTimeEqual (expected supplied : String) : Bool := Id.run do
  let left := expected.toUTF8
  let right := supplied.toUTF8
  let mut difference : UInt8 := if left.size == right.size then 0 else 1
  for i in [:max left.size right.size] do
    let x := left[i]?.getD 0
    let y := right[i]?.getD 0
    difference := difference ||| (x ^^^ y)
  return difference == 0

/-- The application deliberately accepts at most one MiB of JSON per request. -/
def maximumBodyBytes : Nat := 1024 * 1024

/-- The pinned Std.Http server delivers a terminal stream error on failed
framing, including a missing last chunk or invalid trailers. Read through
the end before using even a syntactically complete JSON prefix. -/
private def readBody (body : Std.Http.Body.Stream) : ContextAsync (Except Reply ByteArray) := do
  let invalid := failure 400 "invalid_body" "incomplete or invalid request body"
  let tooLarge := failure 413 "payload_too_large" "request body too large"
  let some framing ← body.getKnownSize | return .error invalid
  let mut bytes := ByteArray.empty
  -- At most one chunk per byte, an optional last chunk with extensions, and EOF.
  for _ in [:maximumBodyBytes + 2] do
    let next ← try Std.Http.Body.Stream.NextChunk.nextChunk body catch _ => return .error invalid
    if ← ContextAsync.isCancelled then
      return .error (failure 408 "request_timeout" "request cancelled")
    let some chunk := next | do
      if let .fixed expected := framing then
        unless bytes.size == expected do return .error invalid
      return .ok bytes
    if bytes.size + chunk.data.size > maximumBodyBytes then return .error tooLarge
    bytes := bytes ++ chunk.data
  return .error tooLarge

private def headerValues (request : Std.Http.Request.Head) (name : String) : Array String :=
  request.headers.toArray.filterMap fun (key, value) =>
    if (toString key).toLower == name then some (toString value) else none

private def requestBody (request : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Except Reply Json) := do
  let post := request.line.method == .post
  if post then
    let headers := headerValues request.line "content-type"
    unless headers.size == 1 do
      return .error (failure 415 "unsupported_media_type" "application/json required")
    let media := ((headers[0]!).splitOn ";").headD ""
    unless media.trimAscii.toString.toLower == "application/json" do
      return .error (failure 415 "unsupported_media_type" "application/json required")
  match ← readBody request.body with
  | .error reply => return .error reply
  | .ok bytes =>
    unless post do return .ok Json.null
    let some source := String.fromUTF8? bytes | return .error (failure 400 "invalid_encoding" "invalid UTF-8")
    return (Experiments.parseJson source).mapError fun _ => failure 400 "invalid_json" "invalid JSON"

/-- A backend and one server-side API key. The key is never returned in a response. -/
structure Application where
  backend : Backend
  apiKey : String

/-- Wraps a backend in the HTTP application used by the server and live tests. -/
def application (backend : Backend) (apiKey : String) : Application := ⟨backend, apiKey⟩

private def dispatch (app : Application) (request : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync Reply := do
  let (path, query) ← match parseTarget (toString request.line.uri) with
    | .ok parsed => pure parsed
    | .error message => return failure 400 "invalid_target" message
  let method := toString request.line.method
  if path == "/healthz" then
    unless method == "GET" do return methodNotAllowed "GET" "method not allowed"
    if let .error reply ← requestBody request then return reply
    return { status := 200, json := Json.mkObj [("status", toJson "ok")] }
  let supplied := headerValues request.line "statsig-api-key"
  unless !app.apiKey.isEmpty && supplied.size == 1 && constantTimeEqual app.apiKey supplied[0]! do
    return failure 401 "invalid_api_key" "invalid API key"
  let body ← match ← requestBody request with
    | .ok body => pure body
    | .error reply => return reply
  Experiments.handle app.backend method path query body

/-- Serialize an API reply with the authentication challenge or allowed method
required for a rejected request. -/
def response (reply : Reply) : Async (Std.Http.Response Std.Http.Body.Full) := do
  let status := (Std.Http.Status.ofCode none reply.status.toUInt16).getD .internalServerError
  let mut builder := Std.Http.Response.new.status status
    |>.header! "content-type" "application/json; charset=utf-8"
    |>.header! "cache-control" "no-store"
    |>.header! "x-content-type-options" "nosniff"
  if reply.status == 401 then
    builder := builder.header! "www-authenticate" "ApiKey realm=\"experiments\", header=\"statsig-api-key\""
  if let some allowed := reply.allow then
    builder := builder.header! "allow" allowed
  builder.fromBytes reply.json.compress.toUTF8

instance : Std.Http.Server.Handler Application where
  ResponseBody := Std.Http.Body.Full
  onRequest app request := do
    let reply ← try dispatch app request catch _ => pure (failure 500 "internal_server_error" "internal server error")
    response reply

/-- Connection, request count and message size limits for the API listener. -/
def config : Std.Http.Config := {
  maxConnections := 256
  maxRequests := 100
  maxHeaders := 50
  maxHeaderBytes := 32768
  maxUriLength := 4096
  maxBodySize := maximumBodyBytes
  maxChunkSize := maximumBodyBytes
  headerTimeout := 5000
  lingeringTimeout := 15000
  keepAliveTimeout := ⟨5000, by decide⟩
  serverName := none
}

end Experiments.Http
