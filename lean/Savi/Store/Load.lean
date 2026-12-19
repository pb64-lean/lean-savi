import Std.Data.HashMap.Lemmas
import Savi.Store.Codec
import Savi.Store.Json

/-!
# Decoding a study

The rows of one study, as the generated selects return them, decoded and
assembled into a `Store` value: its study row, its enrollments by ordinal,
its scores by unit and arm, its admissions by position, its exclusions by
unit and its evaluations by prefix length with their components and
verdicts; and the rows of an account's budget and charges. A stored value
that is not one the runtime writes is refused as `Error.corrupt`.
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

/-- The evaluation as its `evaluations` row alone decodes: no component, no
verdict and no failing name. -/
def _root_.Savi.Evaluation.header (e : Evaluation) : Evaluation :=
  { e with components := [], verdicts := [], decision := Decision.ofLabel e.decision.toLabel [] }

/-- An evaluation decodes as its row alone, then its components by
`componentsOf` and its verdicts by `verdictsOf`, with the decision rebuilt
from the label. -/
theorem evaluationOfRows_eq (terminal : Option EvaluationId) (terminalFailing : List String)
    (r : SelectEvaluations.Row) (components : List SelectEvaluationComponents.Row)
    (verdicts : List SelectVerdicts.Row) :
    evaluationOfRows terminal terminalFailing r components verdicts =
      (do
        let x ← evaluationOfRows none [] r [] []
        let comps ← componentsOf r.val.id components
        let vs ← verdictsOf r.val.id verdicts
        pure { x with
          components := comps
          verdicts := vs
          decision := Decision.ofLabel r.val.decision
            (match terminal with
             | some t =>
               if t.value ≠ r.val.id ∧ r.val.decision = .vetoed then terminalFailing else failingOf vs
             | none => failingOf vs) }) := by
  unfold evaluationOfRows evaluationOfGroup componentsOf verdictsOf
  cases natOf "evaluations" "prefix_length" r.val.prefixLength with
  | error e => rfl
  | ok n =>
    cases digestOf "evaluations" "prefix_digest" r.val.prefixDigest with
    | error e => rfl
    | ok d₁ =>
      cases digestOf "evaluations" "runtime_digest" r.val.runtimeDigest with
      | error e => rfl
      | ok d₂ =>
        cases ratOf "evaluations" "evidence" r.val.evidenceNumerator r.val.evidenceDenominator with
        | error e => rfl
        | ok q =>
          cases componentValues (components.filter fun c => c.val.evaluationId == r.val.id) with
          | error e => rfl
          | ok comps =>
            cases (verdicts.filter fun v => v.val.evaluationId == r.val.id).mapM verdictOfRow with
            | error e => rfl
            | ok vs => rfl

/-- The row of an evaluation alone decodes to a header under its identity
and label. -/
theorem evaluationOfRows_header {r : SelectEvaluations.Row} {x : Evaluation}
    (h : evaluationOfRows none [] r [] [] = .ok x) :
    x.id = ⟨r.val.id⟩ ∧ x.decision.toLabel = r.val.decision ∧ x.header = x := by
  unfold evaluationOfRows evaluationOfGroup at h
  cases h₁ : natOf "evaluations" "prefix_length" r.val.prefixLength with
  | error e => rw [h₁] at h; cases h
  | ok n =>
    cases h₂ : digestOf "evaluations" "prefix_digest" r.val.prefixDigest with
    | error e => rw [h₁, h₂] at h; cases h
    | ok d₁ =>
      cases h₃ : digestOf "evaluations" "runtime_digest" r.val.runtimeDigest with
      | error e => rw [h₁, h₂, h₃] at h; cases h
      | ok d₂ =>
        cases h₄ : ratOf "evaluations" "evidence" r.val.evidenceNumerator
            r.val.evidenceDenominator with
        | error e => rw [h₁, h₂, h₃, h₄] at h; cases h
        | ok q =>
          rw [h₁, h₂, h₃, h₄] at h
          cases h
          exact ⟨rfl, Decision.toLabel_ofLabel _ _,
            by simp only [Evaluation.header, Decision.toLabel_ofLabel]; rfl⟩

/-- The decoded rows of one study as a `Store`: its study row and its
enrollments, scores, admissions, exclusions and evaluations, each paired with
the identity the study row carries, and no other study, budget or charge. -/
def storeOfRows (study : Study) (enrollments : Array SelectEnrollments.Row)
    (scores : Array SelectScores.Row) (admissions : Array SelectAdmissions.Row)
    (exclusions : Array SelectExclusions.Row) (evaluations : Array SelectEvaluations.Row)
    (components : Array SelectEvaluationComponents.Row) (verdicts : Array SelectVerdicts.Row) :
    Except Error Store := do
  let enrollmentRows ← enrollments.toList.mapM enrollmentOfRow
  let scoreRows ← scores.toList.mapM scoreOfRow
  let admissionRows ← admissions.toList.mapM admissionOfRow
  let exclusionRows := exclusions.toList.map exclusionOfRow
  let componentsById := byEvaluation (fun c => c.val.evaluationId) components
  let verdictsById := byEvaluation (fun v => v.val.evaluationId) verdicts
  let terminalFailing ← match study.terminalEvaluation with
    | none => pure []
    | some t => ((verdictsById.getD t.value []).mapM verdictOfRow).map failingOf
  let evaluationRows ← evaluations.toList.mapM fun r =>
    evaluationOfGroup study.terminalEvaluation terminalFailing r
      (componentsById.getD r.val.id []) (verdictsById.getD r.val.id [])
  pure { Store.initial [] with
    studies := [study],
    enrollmentRows := enrollmentRows.map (study.id, ·),
    scoreRows := scoreRows.map (study.id, ·),
    admissionRows := admissionRows.map (study.id, ·),
    exclusionRows := exclusionRows.map (study.id, ·),
    evaluationRows := evaluationRows.map (study.id, ·) }

/-- A group holds the rows of its evaluation in query order. -/
private theorem getD_byEvaluation {α : Type} (key : α → String) (rows : Array α) (id : String) :
    (byEvaluation key rows).getD id [] = rows.toList.filter fun row => key row == id := by
  unfold byEvaluation
  rw [← Array.foldr_toList]
  induction rows.toList with
  | nil => simp
  | cons row rest ih =>
    simp only [List.foldr_cons, Std.HashMap.getD_insert, List.filter_cons]
    split
    · rename_i h
      rw [← ih, eq_of_beq h]
    · exact ih

/-- The grouped decoding of a study's rows is the row-wise one: the terminal
failing names by `terminalFailingOf` and each evaluation by
`evaluationOfRows`. -/
theorem storeOfRows_eq (study : Study) (enrollments : Array SelectEnrollments.Row)
    (scores : Array SelectScores.Row) (admissions : Array SelectAdmissions.Row)
    (exclusions : Array SelectExclusions.Row) (evaluations : Array SelectEvaluations.Row)
    (components : Array SelectEvaluationComponents.Row) (verdicts : Array SelectVerdicts.Row) :
    storeOfRows study enrollments scores admissions exclusions evaluations components verdicts =
      (do
        let enrollmentRows ← enrollments.toList.mapM enrollmentOfRow
        let scoreRows ← scores.toList.mapM scoreOfRow
        let admissionRows ← admissions.toList.mapM admissionOfRow
        let terminalFailing ← terminalFailingOf study.terminalEvaluation verdicts.toList
        let evaluationRows ← evaluations.toList.mapM fun r =>
          evaluationOfRows study.terminalEvaluation terminalFailing r components.toList
            verdicts.toList
        pure { Store.initial [] with
          studies := [study],
          enrollmentRows := enrollmentRows.map (study.id, ·),
          scoreRows := scoreRows.map (study.id, ·),
          admissionRows := admissionRows.map (study.id, ·),
          exclusionRows := (exclusions.toList.map exclusionOfRow).map (study.id, ·),
          evaluationRows := evaluationRows.map (study.id, ·) }) := by
  simp only [storeOfRows, getD_byEvaluation, terminalFailingOf, verdictsOf, evaluationOfRows]
  cases study.terminalEvaluation <;> rfl

end Savi.Store
