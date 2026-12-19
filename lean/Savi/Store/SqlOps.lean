import Savi.Runtime.InMemory
import Savi.Store.Write

/-!
# The runtime over checked queries

The checked queries of one session and the transactions of a backend as
programs of a monad, and the runtime over them: each operation loads the
study's rows into a `Store` value inside one transaction, runs the pure
transition of `Savi.Runtime.Ops` on it and writes back the rows the
transition appended, so that the theorems about the transitions cover the
executed path. Identities are drawn from the host's tickets as the in-memory
runtime draws them, three per identity.
-/

namespace Savi.Store

open SaviDb.Queries

/-- The checked queries of the runtime on one session, as programs of `m`. -/
structure SqlSession (m : Type → Type) where
  /-- `select_study.sql`. -/
  selectStudy : SelectStudy.Params → m (Option SelectStudy.Row)
  /-- `lock_study.sql`. -/
  lockStudy : LockStudy.Params → m (Option LockStudy.Row)
  /-- `select_enrollments.sql`. -/
  selectEnrollments : SelectEnrollments.Params → m (Array SelectEnrollments.Row)
  /-- `select_scores.sql`. -/
  selectScores : SelectScores.Params → m (Array SelectScores.Row)
  /-- `select_admissions.sql`. -/
  selectAdmissions : SelectAdmissions.Params → m (Array SelectAdmissions.Row)
  /-- `select_exclusions.sql`. -/
  selectExclusions : SelectExclusions.Params → m (Array SelectExclusions.Row)
  /-- `select_evaluations.sql`. -/
  selectEvaluations : SelectEvaluations.Params → m (Array SelectEvaluations.Row)
  /-- `select_evaluation_components.sql`. -/
  selectEvaluationComponents :
    SelectEvaluationComponents.Params → m (Array SelectEvaluationComponents.Row)
  /-- `select_verdicts.sql`. -/
  selectVerdicts : SelectVerdicts.Params → m (Array SelectVerdicts.Row)
  /-- `select_budget.sql`. -/
  selectBudget : SelectBudget.Params → m (Option SelectBudget.Row)
  /-- `lock_budget.sql`. -/
  lockBudget : LockBudget.Params → m (Option LockBudget.Row)
  /-- `select_account_charges.sql`. -/
  selectAccountCharges : SelectAccountCharges.Params → m (Array SelectAccountCharges.Row)
  /-- `select_evaluation_id.sql`. -/
  selectEvaluationId : SelectEvaluationId.Params → m (Option SelectEvaluationId.Row)
  /-- `insert_study.sql`. -/
  insertStudy : InsertStudy.Params → m Pgx.Typed.CommandResult
  /-- `insert_charge.sql`. -/
  insertCharge : InsertCharge.Params → m Pgx.Typed.CommandResult
  /-- `insert_enrollment.sql`. -/
  insertEnrollment : InsertEnrollment.Params → m Pgx.Typed.CommandResult
  /-- `insert_score.sql`. -/
  insertScore : InsertScore.Params → m Pgx.Typed.CommandResult
  /-- `insert_admission.sql`. -/
  insertAdmission : InsertAdmission.Params → m Pgx.Typed.CommandResult
  /-- `insert_exclusion.sql`. -/
  insertExclusion : InsertExclusion.Params → m Pgx.Typed.CommandResult
  /-- `insert_evaluation.sql`. -/
  insertEvaluation : InsertEvaluation.Params → m Pgx.Typed.CommandResult
  /-- `insert_evaluation_component.sql`. -/
  insertEvaluationComponent : InsertEvaluationComponent.Params → m Pgx.Typed.CommandResult
  /-- `insert_verdict.sql`. -/
  insertVerdict : InsertVerdict.Params → m Pgx.Typed.CommandResult
  /-- `mark_terminal.sql`. -/
  markTerminal : MarkTerminal.Params → m Pgx.Typed.CommandResult

/-- The programs of `m` that are queries of the session. -/
inductive SqlSession.Query {m : Type → Type} (q : SqlSession m) : {α : Type} → m α → Prop
  /-- `select_study.sql`. -/
  | selectStudy (p : SelectStudy.Params) : q.Query (q.selectStudy p)
  /-- `lock_study.sql`. -/
  | lockStudy (p : LockStudy.Params) : q.Query (q.lockStudy p)
  /-- `select_enrollments.sql`. -/
  | selectEnrollments (p : SelectEnrollments.Params) : q.Query (q.selectEnrollments p)
  /-- `select_scores.sql`. -/
  | selectScores (p : SelectScores.Params) : q.Query (q.selectScores p)
  /-- `select_admissions.sql`. -/
  | selectAdmissions (p : SelectAdmissions.Params) : q.Query (q.selectAdmissions p)
  /-- `select_exclusions.sql`. -/
  | selectExclusions (p : SelectExclusions.Params) : q.Query (q.selectExclusions p)
  /-- `select_evaluations.sql`. -/
  | selectEvaluations (p : SelectEvaluations.Params) : q.Query (q.selectEvaluations p)
  /-- `select_evaluation_components.sql`. -/
  | selectEvaluationComponents (p : SelectEvaluationComponents.Params) :
      q.Query (q.selectEvaluationComponents p)
  /-- `select_verdicts.sql`. -/
  | selectVerdicts (p : SelectVerdicts.Params) : q.Query (q.selectVerdicts p)
  /-- `select_budget.sql`. -/
  | selectBudget (p : SelectBudget.Params) : q.Query (q.selectBudget p)
  /-- `lock_budget.sql`. -/
  | lockBudget (p : LockBudget.Params) : q.Query (q.lockBudget p)
  /-- `select_account_charges.sql`. -/
  | selectAccountCharges (p : SelectAccountCharges.Params) : q.Query (q.selectAccountCharges p)
  /-- `select_evaluation_id.sql`. -/
  | selectEvaluationId (p : SelectEvaluationId.Params) : q.Query (q.selectEvaluationId p)
  /-- `insert_study.sql`. -/
  | insertStudy (p : InsertStudy.Params) : q.Query (q.insertStudy p)
  /-- `insert_charge.sql`. -/
  | insertCharge (p : InsertCharge.Params) : q.Query (q.insertCharge p)
  /-- `insert_enrollment.sql`. -/
  | insertEnrollment (p : InsertEnrollment.Params) : q.Query (q.insertEnrollment p)
  /-- `insert_score.sql`. -/
  | insertScore (p : InsertScore.Params) : q.Query (q.insertScore p)
  /-- `insert_admission.sql`. -/
  | insertAdmission (p : InsertAdmission.Params) : q.Query (q.insertAdmission p)
  /-- `insert_exclusion.sql`. -/
  | insertExclusion (p : InsertExclusion.Params) : q.Query (q.insertExclusion p)
  /-- `insert_evaluation.sql`. -/
  | insertEvaluation (p : InsertEvaluation.Params) : q.Query (q.insertEvaluation p)
  /-- `insert_evaluation_component.sql`. -/
  | insertEvaluationComponent (p : InsertEvaluationComponent.Params) :
      q.Query (q.insertEvaluationComponent p)
  /-- `insert_verdict.sql`. -/
  | insertVerdict (p : InsertVerdict.Params) : q.Query (q.insertVerdict p)
  /-- `mark_terminal.sql`. -/
  | markTerminal (p : MarkTerminal.Params) : q.Query (q.markTerminal p)

/-- A backend of the runtime over checked queries: its sessions, the queries
of a session and its transactions. -/
structure SqlBackend (m : Type → Type) where
  /-- The sessions a transaction runs on. -/
  Session : Type
  /-- The queries of a session. -/
  ops : Session → SqlSession m
  /-- Runs the body in one transaction on a session: on a read-only snapshot,
  or committing what the body wrote when it returns. -/
  transact : {α : Type} → (readOnly : Bool) → (Session → m α) → m α

variable {m : Type → Type} [Monad m] [MonadExcept Error m] {Outcome α : Type}

/-! ### Loading -/

/-- The rows of one study as a `Store` (`storeOfRows`), read through the
selects; `none` when no study row has the identity. -/
def loadStudyWith (q : SqlSession m) (id : StudyId) : m (Option Store) := do
  match ← q.selectStudy { id := id.value } with
  | none => pure none
  | some row =>
    let study ← MonadExcept.ofExcept (studyOfRow row)
    let enrollments ← q.selectEnrollments { studyId := id.value }
    let scores ← q.selectScores { studyId := id.value }
    let admissions ← q.selectAdmissions { studyId := id.value }
    let exclusions ← q.selectExclusions { studyId := id.value }
    let evaluations ← q.selectEvaluations { studyId := id.value }
    let components ← q.selectEvaluationComponents { studyId := id.value }
    let verdicts ← q.selectVerdicts { studyId := id.value }
    MonadExcept.ofExcept ((storeOfRows study enrollments scores admissions exclusions evaluations
      components verdicts).map some)

/-- The charges of an error budget account. -/
def loadChargesWith (q : SqlSession m) (a : AccountId) : m (List ErrorBudgetCharge) := do
  let charges ← q.selectAccountCharges { accountId := a.value }
  MonadExcept.ofExcept (charges.toList.mapM fun c =>
    chargeOf c.val.accountId c.val.studyId c.val.alphaNumerator c.val.alphaDenominator)

/-- The store `register` reads: the named account's budget and charges, and
no study. -/
def loadAccountWith (q : SqlSession m) (account : Option AccountId) : m Store :=
  match account with
  | none => pure (Store.initial [])
  | some a => do
    let budget ← q.selectBudget { id := a.value }
    let budgets ← MonadExcept.ofExcept (match budget with
      | none => pure []
      | some b => (budgetOf b.val.id b.val.boundNumerator b.val.boundDenominator).map ([·]))
    let charges ← loadChargesWith q a
    pure { Store.initial budgets with errorBudgetCharges := charges }

/-- `loadStudyWith`, refusing an unknown study. -/
def loadWith (q : SqlSession m) (id : StudyId) : m Store := do
  match ← loadStudyWith q id with
  | some st => pure st
  | none => throw (.refused .unknownStudy)

/-- Locks the row of the named account and returns the account when it is
stored. -/
def lockAccountWith (q : SqlSession m) (account : Option AccountId) : m (Option AccountId) :=
  match account with
  | none => pure none
  | some a => do
    let row ← q.lockBudget { id := a.value }
    pure (row.map fun _ => a)

/-- Supplies the rows registration can inspect, leaving the order of all
refusals to `Store.register`. An existing study precludes a charge. A
missing account contributes no rows and cannot be charged without a lock. -/
def loadRegistrationWith (q : SqlSession m) (id : StudyId) (account : Option AccountId) :
    m Store := do
  let locked ← lockAccountWith q account
  match ← q.selectStudy { id := id.value } with
  | some row =>
    let study ← MonadExcept.ofExcept (studyOfRow row)
    pure { Store.initial [] with studies := [study] }
  | none => loadAccountWith q locked

/-! ### Writing -/

/-- Inserts a study row. A concurrent registration can claim the identity
after the lookup. -/
def writeStudyWith (q : SqlSession m) (s : Study) : m Unit := do
  let result ← q.insertStudy (studyParams s)
  if result.tag == "INSERT 0 0" then throw (.refused .duplicateStudy)
  else if result.tag == "INSERT 0 1" then pure ()
  else throw (.writeRefused "insert_study")

/-- Inserts a charge row. -/
def writeChargeWith (q : SqlSession m) (c : ErrorBudgetCharge) : m Unit := do
  let params := chargeParams c
  MonadExcept.ofExcept
    (checkNumericPair "error_budget_charges" "alpha" params.alphaNumerator params.alphaDenominator)
  let _ ← q.insertCharge params
  pure ()

/-- Inserts an enrollment row. -/
def writeEnrollmentWith (q : SqlSession m) (id : StudyId) (e : Enrollment) : m Unit := do
  let params ← MonadExcept.ofExcept (enrollmentParams id e)
  let _ ← q.insertEnrollment params
  pure ()

/-- Inserts a score row. -/
def writeScoreWith (q : SqlSession m) (id : StudyId) (r : Score) : m Unit := do
  let params := scoreParams id r
  MonadExcept.ofExcept
    (checkNumericPair "scores" "value" params.valueNumerator params.valueDenominator)
  let _ ← q.insertScore params
  pure ()

/-- Inserts an admission row. -/
def writeAdmissionWith (q : SqlSession m) (id : StudyId) (a : Admission) : m Unit := do
  let params ← MonadExcept.ofExcept (admissionParams id a)
  let _ ← q.insertAdmission params
  pure ()

/-- Inserts an exclusion row. -/
def writeExclusionWith (q : SqlSession m) (id : StudyId) (x : Exclusion) : m Unit := do
  let _ ← q.insertExclusion (exclusionParams id x)
  pure ()

/-- Inserts one component wealth of an evaluation. -/
def writeComponentWith (q : SqlSession m) (e : Evaluation) (index : Nat) (wealth : Rat) :
    m Unit := do
  let params ← MonadExcept.ofExcept (componentParams e index wealth)
  let _ ← q.insertEvaluationComponent params
  pure ()

/-- Inserts a verdict of an evaluation. -/
def writeVerdictWith (q : SqlSession m) (e : Evaluation) (v : Verdict) : m Unit := do
  let _ ← q.insertVerdict (verdictParams e v)
  pure ()

/-- Inserts an evaluation row, then its components and its verdicts. Another
study can claim the same identity even while this study is locked. -/
def writeEvaluationWith (q : SqlSession m) (id : StudyId) (e : Evaluation) : m Unit := do
  let params ← MonadExcept.ofExcept (evaluationParams id e)
  let result ← q.insertEvaluation params
  if result.tag == "INSERT 0 0" then throw (.refused .duplicateEvaluation)
  else if result.tag == "INSERT 0 1" then
    ((List.range e.components.length).zip e.components).forM fun x =>
      writeComponentWith q e x.1 x.2
    e.verdicts.forM (writeVerdictWith q e)
  else throw (.writeRefused "insert_evaluation")

/-- Sets the terminal evaluation of a study, which must change one row. -/
def writeTerminalWith (q : SqlSession m) (id : StudyId) (e : EvaluationId) : m Unit := do
  let result ← q.markTerminal { id := id.value, terminalEvaluation := e.value }
  if result.tag == "UPDATE 1" then pure () else throw (.writeRefused "mark_terminal")

/-- Writes the appended rows in relation order: studies, charges,
enrollments, scores, admissions, exclusions, evaluations, each with its
components then its verdicts, then the terminal marks, each of which must
change one row. -/
def writeWith (q : SqlSession m) (a : Appended) : m Unit := do
  a.studies.forM (writeStudyWith q)
  a.charges.forM (writeChargeWith q)
  a.enrollments.forM fun x => writeEnrollmentWith q x.1 x.2
  a.scores.forM fun x => writeScoreWith q x.1 x.2
  a.admissions.forM fun x => writeAdmissionWith q x.1 x.2
  a.exclusions.forM fun x => writeExclusionWith q x.1 x.2
  a.evaluations.forM fun x => writeEvaluationWith q x.1 x.2
  a.terminal.forM fun x => writeTerminalWith q x.1 x.2

/-! ### Transactions on a study -/

/-- Takes the study's row lock for a write; refuses an unknown study. -/
def lockStudyWith (q : SqlSession m) (id : StudyId) (readOnly : Bool) : m Unit :=
  if readOnly then pure ()
  else do
    let row ← q.lockStudy { id := id.value }
    if row.isSome then pure () else throw (.refused .unknownStudy)

/-- Loads the study, under its row lock for a write, with the stored
identity in the backend's canonical spelling. -/
def loadLockedWith (q : SqlSession m) (id : StudyId) (readOnly : Bool) : m (StudyId × Store) := do
  lockStudyWith q id readOnly
  let st ← loadWith q id
  match st.studies.head? with
  | some s => pure (s.id, st)
  | none => throw (.refused .unknownStudy)

/-- Locks the study row, loads the study, runs the transition and writes
what it appended, on the session of an open transaction. The transition
receives the stored study identity in the backend's canonical spelling. -/
def studyOpIn (q : SqlSession m) (host : Host Outcome) (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)) : m α := do
  let loaded ← loadLockedWith q id false
  let result ← MonadExcept.ofExcept ((f host loaded.1 loaded.2).mapError Error.refused)
  writeWith q (appended loaded.2 result.2)
  pure result.1

/-- `studyOpIn` in one transaction. -/
def studyOpWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error (α × Store)) : m α :=
  sql.transact false fun s => studyOpIn (sql.ops s) host id f

/-- Loads the study and runs a read on it, on the session of an open
transaction. -/
def studyReadIn (q : SqlSession m) (host : Host Outcome) (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error α) : m α := do
  let loaded ← loadLockedWith q id true
  MonadExcept.ofExcept ((f host loaded.1 loaded.2).mapError Error.refused)

/-- `studyReadIn` in a read-only snapshot. -/
def studyReadWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId)
    (f : Host Outcome → StudyId → Store → Except Savi.Error α) : m α :=
  sql.transact true fun s => studyReadIn (sql.ops s) host id f

/-- Refuses an evaluation identity stored under any study: a study load
omits the evaluations of other studies. -/
def checkEvaluationIdWith (q : SqlSession m) (id : EvaluationId) : m Unit := do
  let row ← q.selectEvaluationId { id := id.value }
  if row.isSome then throw (.refused .duplicateEvaluation) else pure ()

/-- Resumes a loaded study in the same transaction. Only a rebuilt evaluation
needs a fresh identity across the database. A cache hit uses its stored identity. -/
def resumeLoadedWith (q : SqlSession m) (host : Host Outcome) (id : StudyId)
    (evalId : EvaluationId) (st : Store) : m Evaluation := do
  let e ← MonadExcept.ofExcept ((st.resume host id evalId).mapError Error.refused)
  if (st.evaluation e.id).isNone then
    checkEvaluationIdWith q e.id
    pure e
  else pure e

/-! ### The runtime -/

/-- Verdicts ordered by condition name in code-point order, which is the
byte order of the names' UTF-8 encoding and so the order
`select_verdicts.sql` reads them back under the collation `"C"`, whatever
the database's default collation: the evaluation `evaluate` returns is the
row a later load yields. -/
def sortVerdicts (verdicts : List Verdict) : List Verdict :=
  verdicts.mergeSort fun a b => Decidable.decide (a.name ≤ b.name)

variable [TicketSource m]

/-- An identity from three tickets, as the in-memory runtime draws it. -/
def identityWith : m String := do
  let a ← (TicketSource.draw : m Ticket)
  let b ← (TicketSource.draw : m Ticket)
  let c ← (TicketSource.draw : m Ticket)
  pure (uuidOfTickets a b c)

/-- Locks the named account's row, loads the account and writes
`Store.register` under the identity, on the session of an open transaction. -/
def registerIn (q : SqlSession m) (host : Host Outcome) (id : StudyId) (spec : StudySpec) :
    m StudyId := do
  let st ← loadRegistrationWith q id spec.budgetAccount
  match st.register host id spec with
  | .error e => throw (.refused e)
  | .ok st' =>
    writeWith q (appended st st')
    pure id

/-- Draws a study identity, locks the named account's row, loads the account
and commits `Store.register`. -/
def registerWith (sql : SqlBackend m) (host : Host Outcome) (spec : StudySpec) : m StudyId := do
  let id ← identityWith
  sql.transact false fun s => registerIn (sql.ops s) host ⟨id⟩ spec

/-- Draws the ticket and commits `Store.enroll`. -/
def enrollWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId) (unit : UnitId)
    (data : EnrollmentData) : m Enrollment := do
  let ticket ← (TicketSource.draw : m Ticket)
  studyOpWith sql host id fun host id st => st.enroll host id unit data ticket

/-- Commits `Store.score`. -/
def scoreWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId) (unit : UnitId)
    (arm : Option Arm) (value : Rat) : m Unit :=
  studyOpWith sql host id fun host id st => (st.score host id unit arm value).map fun st' => ((), st')

/-- Commits `Store.admit`. -/
def admitWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId) (unit : UnitId) :
    m (Option String) :=
  studyOpWith sql host id fun host id st => st.admit host id unit

/-- Locks the study row, loads the study and writes `Store.evaluate` on the
verdicts ordered by condition name (`sortVerdicts`) under the identity, on
the session of an open transaction. The identity check precedes the prefix
check in the pure transition, so a refusal as already evaluated checks the
identity across the database first; the insert checks it atomically with the
write. -/
def evaluateIn (q : SqlSession m) (host : Host Outcome) (id : StudyId)
    (verdicts : List Verdict) (evalId : EvaluationId) : m Evaluation := do
  let loaded ← loadLockedWith q id false
  match loaded.2.evaluate host loaded.1 (sortVerdicts verdicts) evalId with
  | .error .alreadyEvaluated =>
    checkEvaluationIdWith q evalId
    throw (.refused .alreadyEvaluated)
  | .error e => throw (.refused e)
  | .ok (e, st') =>
    writeWith q (appended loaded.2 st')
    pure e

/-- Draws an evaluation identity and commits `evaluateIn`. -/
def evaluateWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId)
    (verdicts : List Verdict) : m Evaluation := do
  let evalId ← identityWith
  sql.transact false fun s => evaluateIn (sql.ops s) host id verdicts ⟨evalId⟩

/-- Loads the study and resumes it under the identity, on the session of an
open transaction. -/
def resumeIn (q : SqlSession m) (host : Host Outcome) (id : StudyId) (evalId : EvaluationId) :
    m Evaluation := do
  let loaded ← loadLockedWith q id true
  resumeLoadedWith q host loaded.1 evalId loaded.2

/-- Draws an identity for a rebuilt evaluation and resumes on a snapshot. -/
def resumeWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId) : m Evaluation := do
  let evalId ← identityWith
  sql.transact true fun s => resumeIn (sql.ops s) host id ⟨evalId⟩

/-- Reads the study on a snapshot. -/
def readWith (sql : SqlBackend m) (host : Host Outcome) (id : StudyId) : m StudyView :=
  studyReadWith sql host id fun _ id st => Store.read id st

/-- The runtime over a backend of checked queries under a host: the monad of
the backend, carrying both. -/
def SqlRuntime (_sql : SqlBackend m) (_host : Host Outcome) : Type → Type := m

namespace SqlRuntime

variable {sql : SqlBackend m} {host : Host Outcome}

instance : Monad (SqlRuntime sql host) := inferInstanceAs (Monad m)

instance : MonadExcept Error (SqlRuntime sql host) := inferInstanceAs (MonadExcept Error m)

instance : TicketSource (SqlRuntime sql host) := inferInstanceAs (TicketSource m)

/-- The runtime over checked queries: `register` draws a study identity,
locks the named account's row, loads the account and runs `Store.register`;
`enroll` draws the ticket and runs `Store.enroll`; `score`, `admit` and
`evaluate` run their transitions, `evaluate` with the verdicts ordered by
condition name (`sortVerdicts`); `resume` and `read` run on a snapshot. -/
instance : Runtime (SqlRuntime sql host) where
  register := registerWith sql host
  enroll := enrollWith sql host
  score := scoreWith sql host
  admit := admitWith sql host
  evaluate := evaluateWith sql host
  resume := resumeWith sql host
  read := readWith sql host

end SqlRuntime

/-! ### The runtime inside one transaction -/

/-- The runtime on the session of an open transaction of a backend under a
host: the session in a reader over the monad of the backend. Its operations
are the transaction bodies of `SqlRuntime`, so several run in one
transaction. -/
def SessionRuntime (sql : SqlBackend m) (_host : Host Outcome) : Type → Type :=
  ReaderT sql.Session m

namespace SessionRuntime

variable {sql : SqlBackend m} {host : Host Outcome}

instance : Monad (SessionRuntime sql host) := inferInstanceAs (Monad (ReaderT sql.Session m))

instance : TicketSource (SessionRuntime sql host) where
  draw := fun _ => (TicketSource.draw : m Ticket)

/-- The operations of `SqlRuntime` without their transactions: identities
and tickets are drawn as there, a writing operation locks the row of its
study, or of the account a registration names, before it reads. -/
instance : Runtime (SessionRuntime sql host) where
  register spec := fun s => do
    let id ← identityWith
    registerIn (sql.ops s) host ⟨id⟩ spec
  enroll id unit data := fun s => do
    let ticket ← (TicketSource.draw : m Ticket)
    studyOpIn (sql.ops s) host id fun host id st => st.enroll host id unit data ticket
  score id unit arm value := fun s =>
    studyOpIn (sql.ops s) host id fun host id st =>
      (st.score host id unit arm value).map fun st' => ((), st')
  admit id unit := fun s => studyOpIn (sql.ops s) host id fun host id st => st.admit host id unit
  evaluate id verdicts := fun s => do
    let evalId ← identityWith
    evaluateIn (sql.ops s) host id verdicts ⟨evalId⟩
  resume id := fun s => do
    let evalId ← identityWith
    resumeIn (sql.ops s) host id ⟨evalId⟩
  read id := fun s => studyReadIn (sql.ops s) host id fun _ id st => Store.read id st

end SessionRuntime

end Savi.Store
