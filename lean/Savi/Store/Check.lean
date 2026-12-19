import Savi.Runtime.Checks
import Savi.Store.Postgres

/-!
# The run-checkable predicates on a persisted store

The eighteen predicates of `Savi.Runtime.Checks` evaluated on a study two
ways: on the loaded store, which is the definition, and through the shipped
queries under `sql/queries`, one per predicate. Sixteen queries compute
their predicate on the loaded store as the set of violating rows, empty
exactly when the predicate holds (`check_evaluations_absorbing.sql` and
`check_evaluations_decided.sql` compare decision labels and, where a loaded
`vetoed` decision carries its own failing names, the names of the failing
verdicts); the two that need the digest of the canonical encoding or the
exact fold, `check_specification_digests_recorded.sql` and
`check_evaluations_sound.sql`, return the rows the predicate reads for it to
be evaluated here. A numeric overflow in the SQL arithmetic uses the exact
Lean report from the same snapshot. The separate protocol order check uses
the canonical study identity and leaves the runtime report unchanged.
-/

namespace Savi.Store

open SaviDb.Queries

/-- The eighteen run-checkable predicates of a study, each as evaluated. -/
structure Report where
  /-- `enrollmentsDense`. -/
  enrollmentsDense : Bool
  /-- `admissionsScored`. -/
  admissionsScored : Bool
  /-- `valuationFixed`. -/
  valuationFixed : Bool
  /-- `admissionsDense`. -/
  admissionsDense : Bool
  /-- `armsFromTickets`. -/
  armsFromTickets : Bool
  /-- `propensitiesWithinFloor`. -/
  propensitiesWithinFloor : Bool
  /-- `propensitiesOnGrid`. -/
  propensitiesOnGrid : Bool
  /-- `selectionRecorded`. -/
  selectionRecorded : Bool
  /-- `inputsComplete`. -/
  inputsComplete : Bool
  /-- `admittedNotExcluded`. -/
  admittedNotExcluded : Bool
  /-- `evaluationsAbsorbing`. -/
  evaluationsAbsorbing : Bool
  /-- `evaluationsSound`. -/
  evaluationsSound : Bool
  /-- `specificationDigestsRecorded`. -/
  specificationDigestsRecorded : Bool
  /-- `evaluationsDecided`. -/
  evaluationsDecided : Bool
  /-- `scoresBounded`. -/
  scoresBounded : Bool
  /-- `budgetsDistinct`. -/
  budgetsDistinct : Bool
  /-- `budgetsNonneg`. -/
  budgetsNonneg : Bool
  /-- `chargesComplete`. -/
  chargesComplete : Bool
deriving DecidableEq, Repr

/-- Whether every predicate holds. -/
def Report.all (r : Report) : Bool :=
  r.enrollmentsDense && r.admissionsScored && r.valuationFixed && r.admissionsDense &&
    r.armsFromTickets && r.propensitiesWithinFloor && r.propensitiesOnGrid && r.selectionRecorded &&
    r.inputsComplete && r.admittedNotExcluded && r.evaluationsAbsorbing && r.evaluationsSound &&
    r.specificationDigestsRecorded && r.evaluationsDecided && r.scoresBounded &&
    r.budgetsDistinct && r.budgetsNonneg && r.chargesComplete

/-- The report of a store for one of its studies: the predicates of
`Savi.Runtime.Checks`. -/
def Report.ofStore (st : Store) (s : Study) : Report :=
  { enrollmentsDense := Savi.enrollmentsDense st s.id
    admissionsScored := Savi.admissionsScored st s
    valuationFixed := Savi.valuationFixed st s
    admissionsDense := Savi.admissionsDense st s.id
    armsFromTickets := Savi.armsFromTickets st s.id
    propensitiesWithinFloor := Savi.propensitiesWithinFloor st s
    propensitiesOnGrid := Savi.propensitiesOnGrid st s.id
    selectionRecorded := Savi.selectionRecorded st s
    inputsComplete := Savi.inputsComplete st s
    admittedNotExcluded := Savi.admittedNotExcluded st s.id
    evaluationsAbsorbing := Savi.evaluationsAbsorbing st s.id
    evaluationsSound := Savi.evaluationsSound st s
    specificationDigestsRecorded := Savi.specificationDigestsRecorded st s.id
    evaluationsDecided := Savi.evaluationsDecided st s
    scoresBounded := Savi.scoresBounded st s
    budgetsDistinct := Savi.budgetsDistinct st
    budgetsNonneg := Savi.budgetsNonneg st
    chargesComplete := Savi.chargesComplete st s }

/-- The error budget accounts, which the two budget predicates read. -/
def loadBudgets (conn : Session) : DbM (List ErrorBudget) := do
  let budgets ← DbM.query (SelectBudgets.run conn {})
  DbM.ofExcept (budgets.toList.mapM fun b =>
    budgetOf b.val.id b.val.boundNumerator b.val.boundDenominator)

private def loadedReport (conn : Session) (st : Store) (s : Study) : DbM Report := do
  let budgets ← loadBudgets conn
  let charges ← match s.specification.budgetAccount with
    | none => pure []
    | some a => loadCharges conn a
  pure (Report.ofStore { st with errorBudgets := budgets, errorBudgetCharges := charges } s)

/-- Loads the study, the budgets and the charges of the study's account
in a read-only snapshot and evaluates the predicates on the loaded store. -/
def check (conn : Conn) (id : StudyId) : DbM Report :=
  transaction conn true fun conn => do
    let st ← load conn id
    let some s := st.studies.head? | throw (.refused .unknownStudy)
    loadedReport conn st s

/-- Check the stronger protocol order separately from the runtime report. -/
def checkAdmissionsOrdered (conn : Conn) (id : StudyId) : DbM Bool :=
  transaction conn true fun session => do
    let st ← load session id
    let some s := st.studies.head? | throw (.refused .unknownStudy)
    pure (admissionsOrdered st s.id)

/-- Check protocol order by looking for violating positions in a read-only snapshot. -/
def checkAdmissionsOrderedSql (conn : Conn) (id : StudyId) : DbM Bool :=
  transaction conn true fun session => do
    let study ← DbM.query (SelectStudy.run session { id := id.value })
    if study.isNone then throw (.refused .unknownStudy)
    pure (← DbM.query (CheckAdmissionsOrdered.run session { studyId := id.value })).isEmpty

/-- The elements of an array column; `corrupt` on a null element, `[]` for a
null array. -/
def elementsOf {α : Type} (table column : String) : Option (Array (Option α)) → Except Error (List α)
  | none => .ok []
  | some a => a.toList.mapM fun
    | some x => .ok x
    | none => .error (.corrupt table column "a null element")

/-- An evaluation row of `check_evaluations_sound.sql` as the `Evaluation`
value `evaluationsSound` reads: its prefix length and digest, its components
from the aggregated arrays, which must be indexed `0, 1, ...`, and its
evidence; the verdicts, decision and build digest are not read. -/
def soundRow (r : CheckEvaluationsSound.Row) : Except Error Evaluation := do
  let prefixLength ← natOf "evaluations" "prefix_length" r.val.prefixLength
  let prefixDigest ← digestOf "evaluations" "prefix_digest" r.val.prefixDigest
  let evidence ← ratOf "evaluations" "evidence" r.val.evidenceNumerator r.val.evidenceDenominator
  let indices ← elementsOf "evaluation_components" "component" r.val.components
  let numerators ← elementsOf "evaluation_components" "wealth_numerator" r.val.wealthNumerators
  let denominators ← elementsOf "evaluation_components" "wealth_denominator" r.val.wealthDenominators
  let naturals ← indices.mapM (natOf32 "evaluation_components" "component")
  unless naturals == List.range numerators.length ∧ numerators.length = denominators.length do
    throw (.corrupt "evaluation_components" "component" "not indexed 0, 1, ... in order")
  let components ← (numerators.zip denominators).mapM fun (n, d) =>
    ratOf "evaluation_components" "wealth" n d
  pure ⟨⟨r.val.id⟩, prefixLength, prefixDigest, components, evidence, [], .continue, runtimeDigest⟩

private def sqlReport (conn : Session) (st : Store) (s : Study) : DbM Report := do
  let params := s.id.value
  let enrollmentsDense := (← DbM.query (CheckEnrollmentsDense.run conn { studyId := params })).isEmpty
  let admissionsScored := (← DbM.query (CheckAdmissionsScored.run conn { studyId := params })).isEmpty
  let valuationFixed := (← DbM.query (CheckValuationFixed.run conn { studyId := params })).isEmpty
  let admissionsDense := (← DbM.query (CheckAdmissionsDense.run conn { studyId := params })).isEmpty
  let armsFromTickets := (← DbM.query (CheckArmsFromTickets.run conn { studyId := params })).isEmpty
  let propensitiesWithinFloor :=
    (← DbM.query (CheckPropensitiesWithinFloor.run conn { studyId := params })).isEmpty
  let propensitiesOnGrid :=
    (← DbM.query (CheckPropensitiesOnGrid.run conn { studyId := params })).isEmpty
  let selectionRecorded :=
    (← DbM.query (CheckSelectionRecorded.run conn { studyId := params })).isEmpty
  let inputsComplete := (← DbM.query (CheckInputsComplete.run conn { studyId := params })).isEmpty
  let admittedNotExcluded :=
    (← DbM.query (CheckAdmittedNotExcluded.run conn { studyId := params })).isEmpty
  let evaluationsAbsorbing :=
    (← DbM.query (CheckEvaluationsAbsorbing.run conn { studyId := params })).isEmpty
  let evaluationsDecided :=
    (← DbM.query (CheckEvaluationsDecided.run conn { studyId := params })).isEmpty
  let scoresBounded := (← DbM.query (CheckScoresBounded.run conn { studyId := params })).isEmpty
  let budgetsDistinct := (← DbM.query (CheckBudgetsDistinct.run conn {})).isEmpty
  let budgetsNonneg := (← DbM.query (CheckBudgetsNonneg.run conn {})).isEmpty
  let chargesComplete := (← DbM.query (CheckChargesComplete.run conn { studyId := params })).isEmpty
  let row ← DbM.query (CheckSpecificationDigestsRecorded.run conn { studyId := params })
  let specificationDigestsRecorded ←
    match row.val.id, row.val.specification, row.val.specificationDigest with
    | some _, some text, some bytes => do
      let spec ← DbM.ofExcept (specificationOf text)
      let d ← DbM.ofExcept (digestOf "studies" "specification_digest" bytes)
      pure (Decidable.decide (d = specificationDigest spec))
    | none, _, _ => pure (row.val.evaluations == some 0)
    | _, _, _ => throw (.corrupt "studies" "specification" "a study row without its columns")
  let rows ← DbM.query (CheckEvaluationsSound.run conn { studyId := params })
  let evaluations ← DbM.ofExcept (rows.toList.mapM soundRow)
  let evaluationsSound :=
    Savi.evaluationsSound { st with evaluationRows := evaluations.map (s.id, ·) } s
  pure (Report.mk enrollmentsDense admissionsScored valuationFixed admissionsDense armsFromTickets
    propensitiesWithinFloor propensitiesOnGrid selectionRecorded inputsComplete
    admittedNotExcluded evaluationsAbsorbing evaluationsSound specificationDigestsRecorded
    evaluationsDecided scoresBounded budgetsDistinct budgetsNonneg chargesComplete)

/-- Evaluates the shipped queries in a read-only snapshot on a study the
loader finds, refusing `unknownStudy` otherwise: a query computing its
predicate holds when it returns no row; the two returning rows feed the
predicate of `Savi.Runtime.Checks`, `specificationDigestsRecorded` on the
study row and `evaluationsSound` on the rebuilt evaluation rows over the
loaded enrollments, scores and admissions. The clause of
`specificationDigestsRecorded` on an identity without a study row is
therefore never reached here; on a persisted store the foreign key
`evaluations_study_id_fkey` discharges it. If a SQL intermediate exceeds the PostgreSQL numeric range,
compute the report with exact rationals from the same snapshot. -/
def checkSql (conn : Conn) (id : StudyId) : DbM Report :=
  transaction conn true fun session => do
    let st ← load session id
    let some s := st.studies.head? | throw (.refused .unknownStudy)
    if let .error e ← session.raw.exec "SAVEPOINT savi_audit" then
      throw (.transaction "savepoint" e)
    try
      sqlReport session st s
    catch err =>
      if let .database (.postgres cause) := err then
        if cause.sqlState? == some "22003" then
          if let .error e ← session.raw.exec "ROLLBACK TO SAVEPOINT savi_audit" then
            throw (.transaction "rollback to savepoint" e)
          return ← loadedReport session st s
      throw err

end Savi.Store
