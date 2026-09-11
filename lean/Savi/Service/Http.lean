import Savi.Service.Calls
import Std.Http

/-!
# The HTTP binding

The service over the toolchain's HTTP/1.1 server: an application answering
one request value with one response value in `IO`, served as a
`Std.Http.Server.Handler` with one route per call, `POST /<call>` with a
JSON body, and the untagged response object in the body of the answer. A
refusal is answered with status 422, a request that is not the route's with
400, as is a body that `admissible` refuses, a path that is none of the seven
with 404, a method other than `POST` with 405 and an `Allow` header, and a
failure of the host's run that is not a refusal with 500.
-/

namespace Savi.Service.Http

open Std.Async (Async ContextAsync)
open Lean (Json)

/-- The service as the toolchain's HTTP server sees it: one call, a request
value to its response value in `IO`. A refusal is a `Response.refused`; a
failure that is not a refusal is raised. -/
structure Application where
  /-- One call. -/
  call : Request → IO Response

/-- The application over a runtime, run in `IO` by the host: a refusal the
run reports becomes `Response.refused`, and a failure it raises stays
raised. -/
def Application.ofRuntime {m : Type → Type} [Monad m] [Runtime m]
    (run : ∀ {α : Type}, m α → IO (Except Error α)) : Application where
  call req := do
    match ← run (Savi.Service.call req) with
    | .ok r => pure r
    | .error e => pure (.refused e)

/-- The path of a call's route: `/` and the call's name. -/
def Call.path (c : Call) : String := "/" ++ c.name

/-- The call whose route has the given path. -/
def Call.ofPath? (path : String) : Option Call := Call.all.find? fun c => Call.path c = path

/-- The status of a response: `200` for what a call returns, `422` for a
refusal. -/
def statusOf : Response → Std.Http.Status
  | .refused _ => .unprocessableEntity
  | _ => .ok

/-- A JSON response with the given status. -/
def jsonResponse (status : Std.Http.Status) (j : Json) :
    Async (Std.Http.Response Std.Http.Body.Full) :=
  Std.Http.Response.withStatus status |>.json j.compress

/-- One request through the application: the route decides the call, the
body is admitted and decodes as its request, the dispatch answers. -/
def Application.handle (app : Application) (req : Std.Http.Request Std.Http.Body.Stream) :
    ContextAsync (Std.Http.Response Std.Http.Body.Any) := do
  let path := toString req.line.uri.path
  match Call.ofPath? path with
  | none => jsonResponse .notFound (Error.unknownRoute path).toJson
  | some c =>
    if req.line.method ≠ .post then
      Std.Http.Response.withStatus .methodNotAllowed |>.header! "Allow" "POST"
        |>.json (Error.methodNotAllowed path).toJson.compress
    else
      let text : Except String String ← do
        try
          let t : String ← req.body.readAll
          pure (Except.ok t)
        catch e => pure (Except.error (toString e))
      match text >>= parseAdmitted >>= Request.ofCall? c with
      | .error msg => jsonResponse .badRequest (Error.malformedRequest msg).toJson
      | .ok request =>
        let answer : Except String Response ← do
          try
            let r ← (app.call request : IO Response)
            pure (Except.ok r)
          catch e => pure (Except.error (toString e))
        match answer with
        | .error msg => jsonResponse .internalServerError (Error.failure msg).toJson
        | .ok r => jsonResponse (statusOf r) r.untagged

instance : Std.Http.Server.Handler Application where
  onRequest := Application.handle

/-- Serves the application at an address with the toolchain server's
default configuration. The server returned is bound, its `localAddr`
carrying the port chosen for a port of `0`, and is stopped with
`shutdownAndWait`. -/
def serve (addr : Std.Net.SocketAddress) (app : Application) : Async Std.Http.Server :=
  Std.Http.Server.serve addr app

end Savi.Service.Http
