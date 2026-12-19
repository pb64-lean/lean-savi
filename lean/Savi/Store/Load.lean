import Savi.Store.Codec
import Savi.Store.Json

/-!
# Loading a study

The rows of one study read through the generated selects and assembled into
a `Store` value: its study row, its enrollments by ordinal, its scores by
unit and arm, its admissions by position, its exclusions by unit and its
evaluations by prefix length with their components and verdicts; and the
store `register` reads, an account's budget and charges. A stored value that
is not one the runtime writes is refused as `Error.corrupt`.
-/

namespace Savi.Store

open SaviDb.Queries

/-- A rational from a pair of `numeric` columns; `corrupt` unless both are
integers and the denominator is positive. -/
def ratOf (table column : String) (num den : Pg.PgNumeric) : Except Error Rat :=
  match Codec.ratOfPair num den with
  | some q => .ok q
  | none => .error (.corrupt table column "not an exact rational with a positive denominator")

/-- A natural number from a `bigint` column; `corrupt` when negative. -/
def natOf (table column : String) (i : Int64) : Except Error Nat :=
  match Codec.natOfInt64? i with
  | some n => .ok n
  | none => .error (.corrupt table column "negative")

/-- A natural number from an `integer` column; `corrupt` when negative. -/
def natOf32 (table column : String) (i : Int32) : Except Error Nat :=
  match Codec.natOfInt32? i with
  | some n => .ok n
  | none => .error (.corrupt table column "negative")

/-- A digest from a `bytea` column; `corrupt` unless it has 32 bytes. -/
def digestOf (table column : String) (b : ByteArray) : Except Error Digest :=
  match Digest.ofByteArray? b with
  | some d => .ok d
  | none => .error (.corrupt table column "not 32 bytes")

/-- The specification from the `specification` column; `corrupt` unless it
decodes and is valid (`StudySpec.validate`), since `register` stores a valid
specification only and the shipped queries presuppose one. -/
def specificationOf (text : String) : Except Error StudySpec :=
  match Json.specOfText? text with
  | .ok s =>
    match s.validate with
    | .ok () => .ok s
    | .error e => .error (.corrupt "studies" "specification" e)
  | .error e => .error (.corrupt "studies" "specification" e)

/-- A `studies` row. -/
def studyOfRow (r : SelectStudy.Row) : Except Error Study := do
  let specification ← specificationOf r.val.specification
  let specificationDigest ← digestOf "studies" "specification_digest" r.val.specificationDigest
  let scoreDigest ← digestOf "studies" "score_digest" r.val.scoreDigest
  pure ⟨⟨r.val.id⟩, specification, specificationDigest, scoreDigest, Status.ofDb r.val.status,
    r.val.terminalEvaluation.map EvaluationId.mk⟩

/-- An `enrollments` row; the propensity's two columns must be present
together. -/
def enrollmentOfRow (r : SelectEnrollments.Row) : Except Error Enrollment := do
  let ordinal ← natOf "enrollments" "ordinal" r.val.ordinal
  let ticket ← match Ticket.ofInt64? r.val.ticket with
    | some t => pure t
    | none => throw (.corrupt "enrollments" "ticket" "outside [0, 2^53)")
  let propensity ← match r.val.propensityNumerator, r.val.propensityDenominator with
    | some n, some d => (ratOf "enrollments" "propensity" n d).map some
    | none, none => pure none
    | _, _ =>
      throw (.corrupt "enrollments" "propensity" "numerator and denominator are recorded together")
  pure ⟨ordinal, ⟨r.val.unitId⟩, ticket, r.val.selected, r.val.arm.map Arm.ofDb, propensity⟩

/-- A `scores` row. -/
def scoreOfRow (r : SelectScores.Row) : Except Error Score := do
  let value ← ratOf "scores" "value" r.val.valueNumerator r.val.valueDenominator
  pure ⟨⟨r.val.unitId⟩, r.val.arm.map Arm.ofDb, value, r.val.clipped⟩

/-- An `admissions` row. -/
def admissionOfRow (r : SelectAdmissions.Row) : Except Error Admission := do
  let position ← natOf "admissions" "position" r.val.position
  pure ⟨position, ⟨r.val.unitId⟩⟩

/-- An `exclusions` row. -/
def exclusionOfRow (r : SelectExclusions.Row) : Exclusion := ⟨⟨r.val.unitId⟩, r.val.rule⟩

/-- An `error_budgets` row from its columns. -/
def budgetOf (id : String) (num den : Pg.PgNumeric) : Except Error ErrorBudget := do
  let bound ← ratOf "error_budgets" "bound" num den
  pure ⟨⟨id⟩, bound⟩

/-- An `error_budget_charges` row from its columns. -/
def chargeOf (account study : String) (num den : Pg.PgNumeric) : Except Error ErrorBudgetCharge := do
  let alpha ← ratOf "error_budget_charges" "alpha" num den
  pure ⟨⟨account⟩, ⟨study⟩, alpha⟩

/-- Groups the query rows by evaluation identity, retaining their order within each group. -/
private def byEvaluation {α : Type} (key : α → String) (rows : Array α) :
    Std.HashMap String (List α) :=
  rows.foldr (init := {}) fun row groups =>
    let id := key row
    groups.insert id (row :: groups.getD id [])

/-- Decodes the ordered component rows of a single evaluation. -/
private def componentValues (rows : List SelectEvaluationComponents.Row) : Except Error (List Rat) := do
  let indices ← rows.mapM fun c => natOf32 "evaluation_components" "component" c.val.component
  unless indices == List.range rows.length do
    throw (.corrupt "evaluation_components" "component" "not indexed 0, 1, ... in order")
  rows.mapM fun c =>
    ratOf "evaluation_components" "wealth" c.val.wealthNumerator c.val.wealthDenominator

/-- The component wealths of an evaluation from its `evaluation_components`
rows, which must be indexed `0, 1, ...` in row order. -/
def componentsOf (evaluation : String) (rows : List SelectEvaluationComponents.Row) :
    Except Error (List Rat) :=
  componentValues (rows.filter fun c => c.val.evaluationId == evaluation)

/-- A `verdicts` row. -/
def verdictOfRow (r : SelectVerdicts.Row) : Except Error Verdict := do
  let inputsDigest ← digestOf "verdicts" "inputs_digest" r.val.inputsDigest
  pure ⟨r.val.condition, r.val.holds, inputsDigest⟩

/-- The verdicts of an evaluation from its `verdicts` rows, in row order. -/
def verdictsOf (evaluation : String) (rows : List SelectVerdicts.Row) : Except Error (List Verdict) :=
  (rows.filter fun v => v.val.evaluationId == evaluation).mapM verdictOfRow

/-- The failing names of a study's terminal evaluation: the names of its
verdicts that do not hold; none without a terminal evaluation. -/
def terminalFailingOf (terminal : Option EvaluationId) (rows : List SelectVerdicts.Row) :
    Except Error (List String) :=
  match terminal with
  | none => pure []
  | some t => (verdictsOf t.value rows).map failingOf

/-- Decodes an evaluation with the component and verdict rows belonging to it. -/
private def evaluationOfGroup (terminal : Option EvaluationId) (terminalFailing : List String)
    (r : SelectEvaluations.Row) (components : List SelectEvaluationComponents.Row)
    (verdicts : List SelectVerdicts.Row) : Except Error Evaluation := do
  let prefixLength ← natOf "evaluations" "prefix_length" r.val.prefixLength
  let prefixDigest ← digestOf "evaluations" "prefix_digest" r.val.prefixDigest
  let runtimeDigest ← digestOf "evaluations" "runtime_digest" r.val.runtimeDigest
  let evidence ← ratOf "evaluations" "evidence" r.val.evidenceNumerator r.val.evidenceDenominator
  let comps ← componentValues components
  let vs ← verdicts.mapM verdictOfRow
  let failing :=
    match terminal with
    | some t =>
      if t.value ≠ r.val.id ∧ r.val.decision = .vetoed then terminalFailing else failingOf vs
    | none => failingOf vs
  pure ⟨⟨r.val.id⟩, prefixLength, prefixDigest, comps, evidence, vs,
    Decision.ofLabel r.val.decision failing, runtimeDigest⟩

/-- An `evaluations` row with its components and verdicts. The decision is
rebuilt from its label and the failing names of the deciding row's
verdicts: the terminal evaluation's for a `vetoed` row of a terminal study
other than the terminal evaluation, which repeats its decision, and the
row's own otherwise. -/
def evaluationOfRows (terminal : Option EvaluationId) (terminalFailing : List String)
    (r : SelectEvaluations.Row) (components : List SelectEvaluationComponents.Row)
    (verdicts : List SelectVerdicts.Row) : Except Error Evaluation :=
  evaluationOfGroup terminal terminalFailing r
    (components.filter fun c => c.val.evaluationId == r.val.id)
    (verdicts.filter fun v => v.val.evaluationId == r.val.id)

/-- The rows of one study as a `Store`: its study row and its enrollments,
scores, admissions, exclusions and evaluations, each paired with the
identity the study row carries, and no other study, budget or charge;
`none` when no study row has the identity. -/
def loadStudy (conn : Session) (id : StudyId) : DbM (Option Store) := do
  match ← DbM.query (SelectStudy.run conn { id := id.value }) with
  | none => pure none
  | some row =>
    let study ← DbM.ofExcept (studyOfRow row)
    let enrollments ← DbM.query (SelectEnrollments.run conn { studyId := id.value })
    let scores ← DbM.query (SelectScores.run conn { studyId := id.value })
    let admissions ← DbM.query (SelectAdmissions.run conn { studyId := id.value })
    let exclusions ← DbM.query (SelectExclusions.run conn { studyId := id.value })
    let evaluations ← DbM.query (SelectEvaluations.run conn { studyId := id.value })
    let components ← DbM.query (SelectEvaluationComponents.run conn { studyId := id.value })
    let verdicts ← DbM.query (SelectVerdicts.run conn { studyId := id.value })
    let enrollmentRows ← DbM.ofExcept (enrollments.toList.mapM enrollmentOfRow)
    let scoreRows ← DbM.ofExcept (scores.toList.mapM scoreOfRow)
    let admissionRows ← DbM.ofExcept (admissions.toList.mapM admissionOfRow)
    let exclusionRows := exclusions.toList.map exclusionOfRow
    let componentsById := byEvaluation (fun c => c.val.evaluationId) components
    let verdictsById := byEvaluation (fun v => v.val.evaluationId) verdicts
    let terminalFailing ← match study.terminalEvaluation with
      | none => pure []
      | some t => DbM.ofExcept (((verdictsById.getD t.value []).mapM verdictOfRow).map failingOf)
    let evaluationRows ← DbM.ofExcept (evaluations.toList.mapM fun r =>
      evaluationOfGroup study.terminalEvaluation terminalFailing r
        (componentsById.getD r.val.id []) (verdictsById.getD r.val.id []))
    pure (some { Store.initial [] with
      studies := [study],
      enrollmentRows := enrollmentRows.map (study.id, ·),
      scoreRows := scoreRows.map (study.id, ·),
      admissionRows := admissionRows.map (study.id, ·),
      exclusionRows := exclusionRows.map (study.id, ·),
      evaluationRows := evaluationRows.map (study.id, ·) })

/-- The charges of an error budget account. -/
def loadCharges (conn : Session) (a : AccountId) : DbM (List ErrorBudgetCharge) := do
  let charges ← DbM.query (SelectAccountCharges.run conn { accountId := a.value })
  DbM.ofExcept (charges.toList.mapM fun c =>
    chargeOf c.val.accountId c.val.studyId c.val.alphaNumerator c.val.alphaDenominator)

/-- The store `register` reads: the named account's budget and charges, and
no study. -/
def loadAccount (conn : Session) (account : Option AccountId) : DbM Store := do
  match account with
  | none => pure (Store.initial [])
  | some a =>
    let budget ← DbM.query (SelectBudget.run conn { id := a.value })
    let budgets ← match budget with
      | none => pure []
      | some b => do
        let row ← DbM.ofExcept (budgetOf b.val.id b.val.boundNumerator b.val.boundDenominator)
        pure [row]
    pure { Store.initial budgets with errorBudgetCharges := ← loadCharges conn a }

/-- `loadStudy`, refusing an unknown study. -/
def load (conn : Session) (id : StudyId) : DbM Store := do
  match ← loadStudy conn id with
  | some st => pure st
  | none => throw (.refused .unknownStudy)

end Savi.Store
