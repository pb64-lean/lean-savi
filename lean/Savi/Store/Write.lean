import Savi.Store.Load

/-!
# Writing what a transition appended

The rows a transition of `Savi.Runtime.Ops` appended to a store, relation by
relation, and their insertion through the generated queries: the suffix of
each list past its length before the transition, and the terminal marks,
the one update path of a study row.
-/

namespace Savi.Store

open SaviDb.Queries

/-- The rows a transition appended, relation by relation, and the studies
whose terminal evaluation it set. -/
structure Appended where
  /-- The study rows appended. -/
  studies : List Study
  /-- The enrollment rows appended, each with its study. -/
  enrollments : List (StudyId × Enrollment)
  /-- The score rows appended, each with its study. -/
  scores : List (StudyId × Score)
  /-- The admission rows appended, each with its study. -/
  admissions : List (StudyId × Admission)
  /-- The exclusion rows appended, each with its study. -/
  exclusions : List (StudyId × Exclusion)
  /-- The evaluation rows appended, each with its study. -/
  evaluations : List (StudyId × Evaluation)
  /-- The charge rows appended. -/
  charges : List ErrorBudgetCharge
  /-- The studies made terminal, each with its terminal evaluation. -/
  terminal : List (StudyId × EvaluationId)
deriving DecidableEq, Repr

/-- The terminal marks between two lists of study rows of equal length in the
same order: the studies whose terminal evaluation is unset in the first list
and set in the second. -/
def terminalMarks : List Study → List Study → List (StudyId × EvaluationId)
  | b :: bs, a :: as =>
    (if b.terminalEvaluation = none then (a.terminalEvaluation.map fun e => (a.id, e)).toList
      else []) ++ terminalMarks bs as
  | _, _ => []

/-- No terminal mark separates a list of study rows from itself. -/
theorem terminalMarks_self (l : List Study) : terminalMarks l l = [] := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    simp only [terminalMarks, ih, List.append_nil]
    split
    · rename_i h
      simp [h]
    · rfl

/-- The rows of a store past those of a store before it, relation by
relation, and the terminal marks between their study rows. -/
def appended (before after : Store) : Appended :=
  ⟨after.studies.drop before.studies.length,
   after.enrollmentRows.drop before.enrollmentRows.length,
   after.scoreRows.drop before.scoreRows.length,
   after.admissionRows.drop before.admissionRows.length,
   after.exclusionRows.drop before.exclusionRows.length,
   after.evaluationRows.drop before.evaluationRows.length,
   after.errorBudgetCharges.drop before.errorBudgetCharges.length,
   terminalMarks before.studies after.studies⟩

/-- Nothing separates a store from itself. -/
theorem appended_self (st : Store) : appended st st = ⟨[], [], [], [], [], [], [], []⟩ := by
  simp [appended, List.drop_length, terminalMarks_self]

/-- A natural number as a `bigint` column value; `corrupt` beyond `2^63`. -/
def int64Of (table column : String) (n : Nat) : Except Error Int64 :=
  match Codec.int64OfNat? n with
  | some i => .ok i
  | none => .error (.corrupt table column "beyond 2^63")

/-- A natural number as an `integer` column value; `corrupt` beyond `2^31`. -/
def int32Of (table column : String) (n : Nat) : Except Error Int32 :=
  match Codec.int32OfNat? n with
  | some i => .ok i
  | none => .error (.corrupt table column "beyond 2^31")

/-- Check the group counts of the numerator and denominator from `Codec.ratToPair`
against PostgreSQL's limit before encoding the query parameters. -/
def checkNumericPair (table field : String) (num den : Pg.PgNumeric) : Except Error Unit := do
  let reason := s!"exceeds the numeric limit of {Codec.maxNumericGroups} base-10000 groups"
  if num.digits.size > Codec.maxNumericGroups then
    throw (.corrupt table (field ++ "_numerator") reason)
  if den.digits.size > Codec.maxNumericGroups then
    throw (.corrupt table (field ++ "_denominator") reason)

/-- The parameters of `insert_study.sql` for a study row. -/
def studyParams (s : Study) : InsertStudy.Params :=
  { id := s.id.value, specification := Json.specToText s.specification,
    specificationDigest := s.specificationDigest.bytes, scoreDigest := s.scoreDigest.bytes }

/-- The parameters of `insert_charge.sql` for a charge row. -/
def chargeParams (c : ErrorBudgetCharge) : InsertCharge.Params :=
  let (num, den) := Codec.ratToPair c.alpha
  { accountId := c.account.value, studyId := c.study.value,
    alphaNumerator := num, alphaDenominator := den }

/-- The parameters of `insert_enrollment.sql` for an enrollment row. -/
def enrollmentParams (id : StudyId) (e : Enrollment) : Except Error InsertEnrollment.Params := do
  let ordinal ← int64Of "enrollments" "ordinal" e.ordinal
  let pair := e.propensity.map Codec.ratToPair
  if let some (num, den) := pair then
    checkNumericPair "enrollments" "propensity" num den
  pure
    { studyId := id.value
      ordinal := ordinal
      unitId := e.unit.value
      ticket := e.ticket.toInt64
      selected := e.selected
      arm := e.arm.map Arm.toDb
      propensityNumerator := pair.map (·.1)
      propensityDenominator := pair.map (·.2) }

/-- The parameters of `insert_score.sql` for a score row. -/
def scoreParams (id : StudyId) (r : Score) : InsertScore.Params :=
  let (num, den) := Codec.ratToPair r.value
  { studyId := id.value, unitId := r.unit.value, arm := r.arm.map Arm.toDb,
    valueNumerator := num, valueDenominator := den,
    clipped := r.clipped }

/-- The parameters of `insert_admission.sql` for an admission row. -/
def admissionParams (id : StudyId) (a : Admission) : Except Error InsertAdmission.Params := do
  let position ← int64Of "admissions" "position" a.position
  pure
    { studyId := id.value
      position := position
      unitId := a.unit.value }

/-- The parameters of `insert_exclusion.sql` for an exclusion row. -/
def exclusionParams (id : StudyId) (x : Exclusion) : InsertExclusion.Params :=
  { studyId := id.value, unitId := x.unit.value, rule := x.rule }

/-- The parameters of `insert_evaluation.sql` for an evaluation row. -/
def evaluationParams (id : StudyId) (e : Evaluation) : Except Error InsertEvaluation.Params := do
  let prefixLength ← int64Of "evaluations" "prefix_length" e.prefixLength
  let (num, den) := Codec.ratToPair e.evidence
  checkNumericPair "evaluations" "evidence" num den
  pure
    { id := e.id.value
      studyId := id.value
      prefixLength := prefixLength
      prefixDigest := e.prefixDigest.bytes
      evidenceNumerator := num
      evidenceDenominator := den
      decision := e.decision.toLabel
      runtimeDigest := e.runtimeDigest.bytes }

/-- The parameters of `insert_evaluation_component.sql` for one component
wealth. -/
def componentParams (e : Evaluation) (index : Nat) (wealth : Rat) :
    Except Error InsertEvaluationComponent.Params := do
  let component ← int32Of "evaluation_components" "component" index
  let (num, den) := Codec.ratToPair wealth
  checkNumericPair "evaluation_components" "wealth" num den
  pure
    { evaluationId := e.id.value
      component := component
      wealthNumerator := num
      wealthDenominator := den }

/-- The parameters of `insert_verdict.sql` for a verdict. -/
def verdictParams (e : Evaluation) (v : Verdict) : InsertVerdict.Params :=
  { evaluationId := e.id.value, condition := v.name, holds := v.holds,
    inputsDigest := v.inputsDigest.bytes }

/-- Writes the appended rows in relation order: studies, charges,
enrollments, scores, admissions, exclusions, evaluations, each with its
components then its verdicts, then the terminal marks, each of which must
change one row. -/
def write (conn : Session) (a : Appended) : DbM Unit := do
  for s in a.studies do
    -- A concurrent registration can claim the identity after the lookup.
    let result ← DbM.query (InsertStudy.run conn (studyParams s))
    if result.tag == "INSERT 0 0" then throw (.refused .duplicateStudy)
    unless result.tag == "INSERT 0 1" do throw (.writeRefused "insert_study")
  for c in a.charges do
    let params := chargeParams c
    DbM.ofExcept (checkNumericPair "error_budget_charges" "alpha" params.alphaNumerator params.alphaDenominator)
    let _ ← DbM.query (InsertCharge.run conn params)
  for (id, e) in a.enrollments do
    let params ← DbM.ofExcept (enrollmentParams id e)
    let _ ← DbM.query (InsertEnrollment.run conn params)
  for (id, r) in a.scores do
    let params := scoreParams id r
    DbM.ofExcept (checkNumericPair "scores" "value" params.valueNumerator params.valueDenominator)
    let _ ← DbM.query (InsertScore.run conn params)
  for (id, ad) in a.admissions do
    let params ← DbM.ofExcept (admissionParams id ad)
    let _ ← DbM.query (InsertAdmission.run conn params)
  for (id, x) in a.exclusions do
    let _ ← DbM.query (InsertExclusion.run conn (exclusionParams id x))
  for (id, e) in a.evaluations do
    let params ← DbM.ofExcept (evaluationParams id e)
    -- Another study can claim the same identity even while this study is locked.
    let result ← DbM.query (InsertEvaluation.run conn params)
    if result.tag == "INSERT 0 0" then throw (.refused .duplicateEvaluation)
    unless result.tag == "INSERT 0 1" do throw (.writeRefused "insert_evaluation")
    for (index, wealth) in (List.range e.components.length).zip e.components do
      let params ← DbM.ofExcept (componentParams e index wealth)
      let _ ← DbM.query (InsertEvaluationComponent.run conn params)
    for v in e.verdicts do
      let _ ← DbM.query (InsertVerdict.run conn (verdictParams e v))
  for (id, e) in a.terminal do
    let result ← DbM.query (MarkTerminal.run conn { id := id.value, terminalEvaluation := e.value })
    unless result.tag == "UPDATE 1" do
      throw (.writeRefused "mark_terminal")

end Savi.Store
