import Std.Sync.Semaphore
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
  /-- An attachment state check or transaction command failed. -/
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

/-- The checked session passed to a connection's ownership callback. Keep
its use inside that callback so every command shares the same ownership. -/
abbrev Session := Pgx.Typed.CheckedConnection SaviDb.database

/-- A checked connection with one asynchronous ownership permit. Copies of
this value share the permit, including copies stored in different environments. -/
structure Conn where
  private mk ::
  private session : Session
  private ownership : Std.Semaphore

/-- Holds exclusive use of the connection throughout an asynchronous action.
Waiting for the permit suspends the action without blocking a worker thread. -/
private def Conn.lease {α : Type} (conn : Conn)
    (body : Session → Std.Async.Async α) : Std.Async.Async α := do
  let permit ← conn.ownership.acquire
  Std.Async.await permit
  try body conn.session
  finally conn.ownership.release

/-- Runs a callback with exclusive use of the checked session. The session
must not escape the callback, and the callback must not reacquire this same
connection. Use `transaction` when several commands need one transaction. -/
def Conn.withSession {α : Type} (conn : Conn) (body : Session → DbM α) : DbM α :=
  ExceptT.mk (conn.lease fun session => (body session).run)

/-- Closes a connection after its current owner and earlier waiters finish. -/
def Conn.close (conn : Conn) : Std.Async.Async Unit :=
  conn.lease fun session => session.raw.close

/-- Attaches the generated contract and takes exclusive ownership of an idle
raw connection. After successful attachment, use only the returned managed
connection; do not reuse or attach the raw connection again. -/
def attach (raw : Pg.Connection) : DbM Conn := do
  unless (← raw.quiescentTransactionStatus?) == some .idle do
    throw (.transaction "attach" (.rejected (.rejectedInvalid "attachment requires an idle connection")))
  let session ← DbM.query (SaviDb.attach raw)
  pure ⟨session, ← Std.Semaphore.new 1⟩

end Savi.Store
