import Savi.Runtime.InMemory
import Savi.Store.Write

/-!
# The PostgreSQL runtime

The `Runtime` instance over PostgreSQL: each operation loads the study's
rows into a `Store` value inside one transaction, runs the pure transition of
`Savi.Runtime.Ops` on it and writes back the rows the transition appended,
so that the theorems about the transitions cover the executed path. Writers
of one study are serialized by locking its row, writers of one account by
locking the account's row; the reads `resume` and `read` take one read-only
snapshot. Identities are drawn from the host's tickets as the in-memory
runtime draws them, three per identity.
-/

namespace Savi.Store

open SaviDb.Queries

/-- What the PostgreSQL runtime runs under: the host, the checked connection
and the host's entropy. -/
structure Env (Outcome : Type) where
  /-- The host. -/
  host : Host Outcome
  /-- The checked connection. -/
  conn : Conn
  /-- One draw of the host's entropy. -/
  draw : Std.Async.Async Ticket

/-- The PostgreSQL runtime: the environment in a reader over the layer's
monad. -/
abbrev Postgres (Outcome : Type) : Type → Type := ReaderT (Env Outcome) DbM

/-- Runs the PostgreSQL runtime under an environment. -/
def Postgres.run {Outcome α : Type} (x : Postgres Outcome α) (env : Env Outcome) :
    Std.Async.Async (Except Error α) :=
  (ReaderT.run x env).run

instance {Outcome : Type} : TicketSource (Postgres Outcome) where
  draw := do
    let env ← MonadReader.read
    monadLift env.draw

/-- Rolls back and closes a session whose idle state cannot be restored. -/
private def rollback (session : Session) : Std.Async.Async (Except Pg.Error Unit) := do
  match ← session.raw.exec "ROLLBACK" with
  | .error e =>
    session.raw.close
    pure (.error e)
  | .ok _ =>
    if (← session.raw.quiescentTransactionStatus?) == some .idle then
      pure (.ok ())
    else
      session.raw.close
      pure (.error (.rejected (.rejectedInvalid "rollback did not restore an idle connection")))

/-- Runs `body` with exclusive ownership of the connection from `begin`
through `commit` or `rollback`. Reads use a read-only repeatable-read snapshot.
Writers read committed rows after acquiring the account or study lock.
An aborted transaction is rolled back even when its body returns success.
Success requires the commit acknowledgement and an idle connection. A
transport failure during commit leaves the outcome unknown. A rollback
failure closes the connection and replaces only a primary transaction failure.
The callback's session must not escape or reacquire the managed connection. -/
def transaction {α : Type} (conn : Conn) (readOnly : Bool)
    (body : Session → DbM α) : DbM α :=
  conn.withSession fun session => ExceptT.mk do
    unless (← session.raw.quiescentTransactionStatus?) == some .idle do
      session.raw.close
      return .error (.transaction "begin" (.rejected (.rejectedInvalid "transaction requires an idle connection")))
    let beginSql := if readOnly then "BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY"
      else "BEGIN ISOLATION LEVEL READ COMMITTED"
    match ← session.raw.exec beginSql with
    | .error e =>
      unless (← session.raw.quiescentTransactionStatus?) == some .idle do session.raw.close
      pure (.error (.transaction "begin" e))
    | .ok _ =>
      let result ← try (body session).run catch e => do
        let _ ← rollback session
        throw e
      match result with
      | .ok a =>
        unless (← session.raw.quiescentTransactionStatus?) == some .inTransaction do
          let _ ← rollback session
          return .error (.transaction "commit" (.rejected (.rejectedInvalid "body did not leave an active transaction")))
        match ← session.raw.exec "COMMIT" with
        | .ok tags =>
          if (← session.raw.quiescentTransactionStatus?) != some .idle then
            session.raw.close
            pure (.error (.transaction "commit" (.rejected (.rejectedInvalid "commit did not restore an idle connection"))))
          else if tags != #["COMMIT"] then
            pure (.error (.transaction "commit" (.rejected (.rejectedInvalid s!"unexpected commit response: {repr tags}"))))
          else
            pure (.ok a)
        | .error e =>
          let _ ← rollback session
          pure (.error (.transaction "commit" e))
      | .error err =>
        match ← rollback session with
        | .ok _ => pure (.error err)
        | .error e =>
          match err with
          | .transaction _ _ => pure (.error (.transaction "rollback" e))
          | _ => pure (.error err)

/-- Locks the study row, loads the study, runs the transition and writes
what it appended, in one transaction. The transition receives the stored
study identity in PostgreSQL's canonical UUID spelling. -/
def studyOp {Outcome α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)) : Postgres Outcome α := do
  let env ← MonadReader.read
  transaction env.conn false fun conn => do
    unless (← DbM.query (LockStudy.run conn { id := id.value })).isSome do
      throw (.refused .unknownStudy)
    let st ← load conn id
    let some s := st.studies.head? | throw (.refused .unknownStudy)
    match f env.host s.id st with
    | .error e => throw (.refused e)
    | .ok (a, st') =>
      write conn (appended st st')
      pure a

/-- Loads the study in a read-only snapshot and runs a read on it. -/
def studyRead {Outcome α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error α) : Postgres Outcome α := do
  let env ← MonadReader.read
  transaction env.conn true fun conn => do
    let st ← load conn id
    let some s := st.studies.head? | throw (.refused .unknownStudy)
    match f env.host s.id st with
    | .error e => throw (.refused e)
    | .ok a => pure a

/-- An identity from three tickets, as the in-memory runtime draws it. -/
def identity {Outcome : Type} : Postgres Outcome String := do
  let a ← (TicketSource.draw : Postgres Outcome Ticket)
  let b ← (TicketSource.draw : Postgres Outcome Ticket)
  let c ← (TicketSource.draw : Postgres Outcome Ticket)
  pure (uuidOfTickets a b c)

/-- Verdicts ordered by condition name in code-point order, which is the
byte order of the names' UTF-8 encoding and so the order
`select_verdicts.sql` reads them back under the collation `"C"`, whatever
the database's default collation: the evaluation `evaluate` returns is the
row a later load yields. -/
def sortVerdicts (verdicts : List Verdict) : List Verdict :=
  verdicts.mergeSort fun a b => Decidable.decide (a.name ≤ b.name)

/-- The PostgreSQL runtime: `register` draws a study identity, locks the
named account's row, loads the account and runs `Store.register`; `enroll`
draws the ticket and runs `Store.enroll`; `score`, `admit` and `evaluate`
run their transitions, `evaluate` with the verdicts ordered by condition
name (`sortVerdicts`); `resume` and `read` run on a snapshot. -/
instance {Outcome : Type} : Runtime (Postgres Outcome) where
  register spec := do
    let id : StudyId := ⟨← identity⟩
    let env ← MonadReader.read
    transaction env.conn false fun conn => do
      if let some account := spec.budgetAccount then
        unless (← DbM.query (LockBudget.run conn { id := account.value })).isSome do
          throw (.refused .unknownAccount)
      if (← DbM.query (LockStudy.run conn { id := id.value })).isSome then
        throw (.refused .duplicateStudy)
      let st ← loadAccount conn spec.budgetAccount
      match st.register env.host id spec with
      | .error e => throw (.refused e)
      | .ok st' =>
        write conn (appended st st')
        pure id
  enroll id unit data := do
    let ticket ← (TicketSource.draw : Postgres Outcome Ticket)
    studyOp id fun host id st => st.enroll host id unit data ticket
  score id unit arm value :=
    studyOp id fun host id st => (st.score host id unit arm value).map fun st' => ((), st')
  admit id unit := studyOp id fun host id st => st.admit host id unit
  evaluate id verdicts := do
    let evalId : EvaluationId := ⟨← identity⟩
    studyOp id fun host id st => st.evaluate host id (sortVerdicts verdicts) evalId
  resume id := do
    let evalId : EvaluationId := ⟨← identity⟩
    studyRead id fun host id st => st.resume host id evalId
  read id := studyRead id fun _ id st => Store.read id st

/-- The parameters of `insert_error_budget.sql` for an account. -/
def budgetParams (b : ErrorBudget) : InsertErrorBudget.Params :=
  let (num, den) := Codec.ratToPair b.bound
  { id := b.id.value, boundNumerator := num, boundDenominator := den }

/-- Creates an error budget account, which exists before any operation. -/
def createBudget (conn : Conn) (b : ErrorBudget) : DbM Unit :=
  conn.withSession fun session => do
    let params := budgetParams b
    DbM.ofExcept (checkNumericPair "error_budgets" "bound" params.boundNumerator params.boundDenominator)
    let _ ← DbM.query (InsertErrorBudget.run session params)

end Savi.Store
