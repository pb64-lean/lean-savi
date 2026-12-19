import Savi.Store.SqlOps

/-!
# The PostgreSQL runtime

The `Runtime` instance over PostgreSQL: the runtime over checked queries of
`Savi.Store.SqlOps` on the generated queries and the transactions of a
connection. Writers of one study are serialized by locking its row, writers
of one account by locking the account's row; the reads `resume` and `read`
take one read-only snapshot.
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

/-- The generated queries on a session. -/
def Postgres.sqlSession (session : Session) : SqlSession DbM where
  selectStudy p := DbM.query (SelectStudy.run session p)
  lockStudy p := DbM.query (LockStudy.run session p)
  selectEnrollments p := DbM.query (SelectEnrollments.run session p)
  selectScores p := DbM.query (SelectScores.run session p)
  selectAdmissions p := DbM.query (SelectAdmissions.run session p)
  selectExclusions p := DbM.query (SelectExclusions.run session p)
  selectEvaluations p := DbM.query (SelectEvaluations.run session p)
  selectEvaluationComponents p := DbM.query (SelectEvaluationComponents.run session p)
  selectVerdicts p := DbM.query (SelectVerdicts.run session p)
  selectBudget p := DbM.query (SelectBudget.run session p)
  lockBudget p := DbM.query (LockBudget.run session p)
  selectAccountCharges p := DbM.query (SelectAccountCharges.run session p)
  selectEvaluationId p := DbM.query (SelectEvaluationId.run session p)
  insertStudy p := DbM.query (InsertStudy.run session p)
  insertCharge p := DbM.query (InsertCharge.run session p)
  insertEnrollment p := DbM.query (InsertEnrollment.run session p)
  insertScore p := DbM.query (InsertScore.run session p)
  insertAdmission p := DbM.query (InsertAdmission.run session p)
  insertExclusion p := DbM.query (InsertExclusion.run session p)
  insertEvaluation p := DbM.query (InsertEvaluation.run session p)
  insertEvaluationComponent p := DbM.query (InsertEvaluationComponent.run session p)
  insertVerdict p := DbM.query (InsertVerdict.run session p)
  markTerminal p := DbM.query (MarkTerminal.run session p)

/-- The PostgreSQL backend: the generated queries in the transactions of a
connection. -/
def Postgres.sqlBackend (conn : Conn) : SqlBackend DbM where
  Session := Session
  ops := Postgres.sqlSession
  transact := transaction conn

/-- The entropy of an environment as the ticket source of the layer's monad. -/
@[reducible] def Postgres.ticketSource {Outcome : Type} (env : Env Outcome) : TicketSource DbM :=
  ⟨monadLift env.draw⟩

/-- The rows of one study as a `Store`: its study row and its enrollments,
scores, admissions, exclusions and evaluations, each paired with the
identity the study row carries, and no other study, budget or charge;
`none` when no study row has the identity. -/
def loadStudy (conn : Session) (id : StudyId) : DbM (Option Store) :=
  loadStudyWith (Postgres.sqlSession conn) id

/-- The charges of an error budget account. -/
def loadCharges (conn : Session) (a : AccountId) : DbM (List ErrorBudgetCharge) :=
  loadChargesWith (Postgres.sqlSession conn) a

/-- The store `register` reads: the named account's budget and charges, and
no study. -/
def loadAccount (conn : Session) (account : Option AccountId) : DbM Store :=
  loadAccountWith (Postgres.sqlSession conn) account

/-- `loadStudy`, refusing an unknown study. -/
def load (conn : Session) (id : StudyId) : DbM Store :=
  loadWith (Postgres.sqlSession conn) id

/-- Writes the appended rows in relation order: studies, charges,
enrollments, scores, admissions, exclusions, evaluations, each with its
components then its verdicts, then the terminal marks, each of which must
change one row. -/
def write (conn : Session) (a : Appended) : DbM Unit :=
  writeWith (Postgres.sqlSession conn) a

/-- Locks the study row, loads the study, runs the transition and writes
what it appended, in one transaction. The transition receives the stored
study identity in PostgreSQL's canonical UUID spelling. -/
def studyOp {Outcome α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)) : Postgres Outcome α :=
  fun env => studyOpWith (Postgres.sqlBackend env.conn) env.host id f

/-- Loads the study in a read-only snapshot and runs a read on it. -/
def studyRead {Outcome α : Type} (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error α) : Postgres Outcome α :=
  fun env => studyReadWith (Postgres.sqlBackend env.conn) env.host id f

/-- Resumes a loaded study in the same transaction. Only a rebuilt evaluation
needs a fresh identity across the database. A cache hit uses its stored identity. -/
def resumeLoaded {Outcome : Type} (conn : Session) (host : Host Outcome) (id : StudyId)
    (evalId : EvaluationId) (st : Store) : DbM Evaluation :=
  resumeLoadedWith (Postgres.sqlSession conn) host id evalId st

/-- An identity from three tickets, as the in-memory runtime draws it. -/
def identity {Outcome : Type} : Postgres Outcome String := do
  let a ← (TicketSource.draw : Postgres Outcome Ticket)
  let b ← (TicketSource.draw : Postgres Outcome Ticket)
  let c ← (TicketSource.draw : Postgres Outcome Ticket)
  pure (uuidOfTickets a b c)

/-- The PostgreSQL runtime: the runtime over checked queries
(`SqlRuntime`) on the environment's connection, host and entropy. -/
instance {Outcome : Type} : Runtime (Postgres Outcome) where
  register spec := fun env =>
    letI := Postgres.ticketSource env
    registerWith (Postgres.sqlBackend env.conn) env.host spec
  enroll id unit data := fun env =>
    letI := Postgres.ticketSource env
    enrollWith (Postgres.sqlBackend env.conn) env.host id unit data
  score id unit arm value := fun env =>
    scoreWith (Postgres.sqlBackend env.conn) env.host id unit arm value
  admit id unit := fun env => admitWith (Postgres.sqlBackend env.conn) env.host id unit
  evaluate id verdicts := fun env =>
    letI := Postgres.ticketSource env
    evaluateWith (Postgres.sqlBackend env.conn) env.host id verdicts
  resume id := fun env =>
    letI := Postgres.ticketSource env
    resumeWith (Postgres.sqlBackend env.conn) env.host id
  read id := fun env => readWith (Postgres.sqlBackend env.conn) env.host id

/-- The parameters of `insert_error_budget.sql` for an account. -/
def budgetParams (b : ErrorBudget) : InsertErrorBudget.Params :=
  let (num, den) := Codec.ratToPair b.bound
  { id := b.id.value, boundNumerator := num, boundDenominator := den }

/-- Creates an error budget account with a nonnegative bound. -/
def createBudget (conn : Conn) (b : ErrorBudget) : DbM Unit :=
  conn.withSession fun session => do
    if b.bound < 0 then throw (.corrupt "error_budgets" "bound" "negative")
    let params := budgetParams b
    DbM.ofExcept (checkNumericPair "error_budgets" "bound" params.boundNumerator params.boundDenominator)
    let _ ← DbM.query (InsertErrorBudget.run session params)

end Savi.Store
