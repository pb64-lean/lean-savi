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

private def readBody (body : Std.Http.Body.Stream) :
    Nat → ByteArray → ContextAsync (Except Reply ByteArray)
  | 0, _ => pure (.error (failure 413 "payload_too_large" "request body too large"))
  | fuel + 1, bytes => do
    let chunk ← Std.Http.Body.Stream.NextChunk.nextChunk body
    if ← ContextAsync.isCancelled then
      return .error (failure 408 "request_timeout" "request cancelled")
    match chunk with
    | none => return .ok bytes
    | some chunk =>
      if bytes.size + chunk.data.size > maximumBodyBytes then
        return .error (failure 413 "payload_too_large" "request body too large")
      readBody body fuel (bytes ++ chunk.data)

private def headerValues (request : Std.Http.Request.Head) (name : String) : Array String :=
  request.headers.toArray.filterMap fun (key, value) =>
    if (toString key).toLower == name then some (toString value) else none

private def readJson (request : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Except Reply Json) := do
  let headers := headerValues request.line "content-type"
  unless headers.size == 1 do
    return .error (failure 415 "unsupported_media_type" "application/json required")
  let media := ((headers[0]!).splitOn ";").headD ""
  unless media.trimAscii.toString.toLower == "application/json" do
    return .error (failure 415 "unsupported_media_type" "application/json required")
  match ← readBody request.body (maximumBodyBytes + 1) ByteArray.empty with
  | .error reply => return .error reply
  | .ok bytes =>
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
    return if method == "GET" then
      { status := 200, json := Json.mkObj [("status", toJson "ok")] }
    else failure 405 "method_not_allowed" "method not allowed"
  let supplied := headerValues request.line "statsig-api-key"
  unless !app.apiKey.isEmpty && supplied.size == 1 && constantTimeEqual app.apiKey supplied[0]! do
    return failure 401 "invalid_api_key" "invalid API key"
  let body ← if method == "POST" then
    match ← readJson request with
    | .ok body => pure body
    | .error reply => return reply
  else pure Json.null
  Experiments.handle app.backend method path query body

private def response (reply : Reply) : Async (Std.Http.Response Std.Http.Body.Full) := do
  let status := (Std.Http.Status.ofCode none reply.status.toUInt16).getD .internalServerError
  (Std.Http.Response.new.status status
    |>.header! "content-type" "application/json; charset=utf-8"
    |>.header! "cache-control" "no-store"
    |>.header! "x-content-type-options" "nosniff").fromBytes reply.json.compress.toUTF8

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
