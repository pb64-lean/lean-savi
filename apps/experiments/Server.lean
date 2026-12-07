import experiments.Http

namespace Experiments.Server

open Std.Async

structure Options where
  host : String := "127.0.0.1"
  port : Nat := 8080
  migrate : Bool := false
  migrations : List String := []
  help : Bool := false

/-- Parses listener settings and selects bundled or caller-supplied migration paths. -/
def parseOptions (args : List String) : Except String Options := go args {} where
  go : List String → Options → Except String Options
    | [], options =>
      if options.migrate && !options.migrations.isEmpty then
        .error "use either --migrate or --migration PATH"
      else .ok options
    | "--host" :: host :: rest, options => go rest { options with host }
    | "--port" :: port :: rest, options => do
      let some port := port.toNat? | throw "--port must be an integer in 0..65535"
      unless port ≤ 65535 do throw "--port must be an integer in 0..65535"
      go rest { options with port }
    | "--migrate" :: rest, options => go rest { options with migrate := true }
    | "--migration" :: path :: rest, options =>
      go rest { options with migrations := options.migrations ++ [path] }
    | "--help" :: rest, options => go rest { options with help := true }
    | _, _ => .error "unknown option or missing argument; use --help"

private def migrationNames : List String := [
  "0001_schema_and_types.sql", "0002_studies.sql", "0003_enrollments.sql",
  "0004_scores.sql", "0005_admissions.sql", "0006_exclusions.sql",
  "0007_evaluations.sql", "0008_evaluation_components.sql", "0009_verdicts.sql",
  "0010_error_budgets.sql", "0011_error_budget_charges.sql", "0012_triggers.sql",
  "0013_terminal_evaluation.sql"
]

private def runfile (relative : String) : IO String := do
  let roots := #[← IO.getEnv "RUNFILES_DIR", ← IO.getEnv "TEST_SRCDIR",
    some s!"{← IO.appPath}.runfiles"]
  for root in roots do
    if let some root := root then
      for repository in ["_main", "lean-savi+"] do
        let path := System.FilePath.mk root / repository / relative
        if ← path.pathExists then return path.toString
  throw (IO.userError "bundled migrations unavailable; use --migration PATH")

/-- Applies a nonempty list of SAVI migrations and the experiment catalog in one transaction. -/
def migrate (raw : Pg.Connection) (paths : List String) : Async Unit := do
  if paths.isEmpty then return
  let .ok _ ← raw.exec "BEGIN" | throw (IO.userError "cannot start migration transaction")
  try
    for path in paths do
      let source ← IO.FS.readFile path
      let .ok _ ← raw.exec source | throw (IO.userError "migration failed")
    let .ok () ← Experiments.migrateCatalog raw
      | throw (IO.userError "experiment catalog migration failed")
    let .ok _ ← raw.exec "COMMIT" | throw (IO.userError "migration commit failed")
  catch error =>
    let _ ← raw.exec "ROLLBACK"
    throw error

private def listen (host : Std.Net.IPv4Addr) (port : UInt16)
    (backend : Backend) (apiKey : String) : Async Unit := do
  let server ← Std.Http.Server.serve (.v4 { addr := host, port })
    (Http.application backend apiKey) Http.config
  try
    if let some address := server.localAddr then
      IO.println s!"Experiments API listening on http://{address}"
      (← IO.getStdout).flush
    server.waitShutdown
  catch error =>
    server.shutdownAndWait
    throw error

private def serve (options : Options) (databaseUrl apiKey : String) : Async Unit := do
  let some host := Std.Net.IPv4Addr.ofString options.host
    | throw (IO.userError "--host must be an IPv4 address")
  let paths ← if options.migrate then
    migrationNames.mapM fun name => runfile ("sql/migrations/" ++ name)
  else pure options.migrations
  let raw ← Pg.connectUri databaseUrl
  let initialized ← try
    migrate raw paths
    Experiments.initialize raw
  catch error =>
    raw.close
    throw error
  let backend ← match initialized with
    | .ok backend => pure backend
    | .error _ =>
      raw.close
      throw (IO.userError "database initialization failed")
  try
    listen host options.port.toUInt16 backend apiKey
  finally backend.conn.close

/-- Runs the API with credentials from the environment and explicit listener options. -/
def main (args : List String) : IO UInt32 := do
  let options ← match parseOptions args with
    | .ok options => pure options
    | .error message => IO.eprintln message; return 2
  if options.help then
    IO.println "Usage: server [--host IPv4] [--port 0..65535] [--migrate | --migration PATH ...]"
    IO.println "Requires SAVI_DATABASE_URL and SAVI_API_KEY. --migrate initializes a new database."
    return 0
  let some databaseUrl ← IO.getEnv "SAVI_DATABASE_URL"
    | IO.eprintln "SAVI_DATABASE_URL is required"; return 2
  let some apiKey ← IO.getEnv "SAVI_API_KEY"
    | IO.eprintln "SAVI_API_KEY is required"; return 2
  if databaseUrl.isEmpty || apiKey.isEmpty then
    IO.eprintln "SAVI_DATABASE_URL and SAVI_API_KEY must be nonempty"
    return 2
  try
    (serve options databaseUrl apiKey).block
    return 0
  catch _ =>
    IO.eprintln "Experiments API stopped: listener, database connection, or initialization failed."
    return 1

end Experiments.Server
