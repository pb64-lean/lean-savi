import Savi.Runtime.Ops
import SaviDb

/-!
# The PostgreSQL store

The persistence layer: the schema of the specification as the migrations
under `sql/migrations`, one query per runtime operation and per run-checkable
predicate under `sql/queries`, the checked types and query runners the
generated library `SaviDb` derives from them, the codecs between the row
values of the runtime and the column values of the schema, and the PostgreSQL
runtime, which loads a study's rows into a `Store` value, runs the transition
of `Savi.Runtime.Ops` on it and writes back the rows the transition
appended. This module holds the failures of the layer and the monad the
generated queries run in.
-/

namespace Savi.Store

/-- The failures of the PostgreSQL store. -/
inductive Error
  /-- The transition refused; nothing was written. -/
  | refused (e : Savi.Error)
  /-- A generated query or the attachment failed. -/
  | database (e : Pgx.Typed.Error)
  /-- A transaction command failed: `begin`, `commit` or `rollback`. -/
  | transaction (stage : String) (e : Pg.Error)
  /-- A stored value is not one the runtime writes: the table, the column and
  the reason. -/
  | corrupt (table column reason : String)
  /-- A write changed no row where one was expected: the query. -/
  | writeRefused (query : String)
deriving Repr

/-- The refusal of a transition, when the failure is one. -/
def Error.refused? : Error → Option Savi.Error
  | .refused e => some e
  | _ => none

/-- The monad the layer runs in: the failures in an exception layer over the
asynchronous monad the generated queries run in. -/
abbrev DbM : Type → Type := ExceptT Error Std.Async.Async

/-- Runs a generated query, raising its failure. -/
def DbM.query {α : Type} (x : Std.Async.Async (Except Pgx.Typed.Error α)) : DbM α := do
  match ← (x : Std.Async.Async (Except Pgx.Typed.Error α)) with
  | .ok a => pure a
  | .error e => throw (.database e)

/-- Raises the failure of a pure conversion. -/
def DbM.ofExcept {α : Type} : Except Error α → DbM α
  | .ok a => pure a
  | .error e => throw e

/-- The checked connection the generated queries run on. -/
abbrev Conn := Pgx.Typed.CheckedConnection SaviDb.database

end Savi.Store
