import Savi.Spec.Assign
import Savi.Runtime.Store
import Savi.Runtime.Digest
import Savi.Runtime.Ops

/-!
# Run-checkable predicates

The hypotheses of the theorems that stored data can check, each a `Bool`
over the store and each evaluated on a persisted store by the query its
docstring names. The operations preserve `Store.Invariant` and
`Store.ChargesComplete`.
-/

namespace Savi

/-- The ordinals of a study's enrollments are `0, 1, ...` in row order.
Evaluated by `sql/queries/check_enrollments_dense.sql`. -/
def enrollmentsDense (st : Store) (id : StudyId) : Bool :=
  Decidable.decide
    ((st.enrollments id).map Enrollment.ordinal = List.range (st.enrollments id).length)

/-- Every admitted unit of a study has complete scores for its design.
Evaluated by `sql/queries/check_admissions_scored.sql`. -/
def admissionsScored (st : Store) (s : Study) : Bool :=
  (st.admissions s.id).all fun a => scoresComplete s.spec.design (st.scores s.id a.unit)

/-- The study row's `score_digest` is the registered specification's.
Evaluated by `sql/queries/check_valuation_fixed.sql`. -/
def valuationFixed (st : Store) (s : Study) : Bool :=
  Decidable.decide (st.scoreDigest s.id = some s.specification.scoreDigest)

/-- The positions of a study's admissions are `0, 1, ...` once ordered.
Evaluated by `sql/queries/check_admissions_dense.sql`. -/
def admissionsDense (st : Store) (id : StudyId) : Bool :=
  Decidable.decide ((acceptedPrefix (st.admissions id)).map Admission.position =
    List.range (st.admissions id).length)

/-- The protocol requires dense positions in row order and exactly the corresponding
prefix of selected, unexcluded units. Evaluated by `sql/queries/check_admissions_ordered.sql`
on rows loaded in position and ordinal order. -/
def admissionsOrdered (st : Store) (id : StudyId) : Bool :=
  let rows := st.admissions id
  let eligible := (st.enrollments id).filter fun e => e.selected && (st.excluded id e.unit).isNone
  decide (acceptedPrefix rows = rows) && admissionsDense st id &&
    decide ((acceptedPrefix rows).map Admission.unit = (eligible.map Enrollment.unit).take rows.length)

/-- Every enrollment of a study records an arm and a propensity together or
neither, and the arm is the one the propensity decides with the ticket.
Evaluated by `sql/queries/check_arms_from_tickets.sql`. -/
def armsFromTickets (st : Store) (id : StudyId) : Bool :=
  (st.enrollments id).all fun e =>
    match e.arm, e.propensity with
    | some a, some p => Decidable.decide (a = armOf p e.ticket)
    | none, none => true
    | _, _ => false

/-- Every recorded propensity of a study lies strictly between `0` and `1`
and equals the registered ticket-grid propensity under a fixed allocation.
Under an adaptive allocation with floor `f`, it lies inside `[f, 1 - f]`.
Evaluated by `sql/queries/check_propensities_within_floor.sql`. -/
def propensitiesWithinFloor (st : Store) (s : Study) : Bool :=
  (st.enrollments s.id).all fun e =>
    match e.propensity with
    | none => true
    | some p =>
      Decidable.decide (0 < p ∧ p < 1) &&
        match s.specification.allocation with
        | some (.adaptive f) => Decidable.decide (f ≤ p ∧ p ≤ 1 - f)
        | some (.fixed _) => Decidable.decide (p = propensity s.specification 1)
        | none => true

/-- Every recorded propensity of a study lies on the ticket grid: it is
`k / 2^53` for a natural `k` with `0 < k < 2^53`, so that the fraction of
tickets its arm rule assigns the candidate arm is the propensity itself,
which the exogeneity of the assignment under uniform tickets needs. Decided
as `k = (p · 2^53).num.toNat` with `0 < k < 2^53` and `p = k / 2^53`;
`propensities_on_grid` is its unfolding. Evaluated by
`sql/queries/check_propensities_on_grid.sql`. -/
def propensitiesOnGrid (st : Store) (id : StudyId) : Bool :=
  (st.enrollments id).all fun e =>
    match e.propensity with
    | none => true
    | some p =>
      let k : Nat := (p * 2 ^ 53).num.toNat
      Decidable.decide (0 < k ∧ k < 2 ^ 53 ∧ p = (k : Rat) / (2 : Rat) ^ 53)

/-- Every enrollment of a study records the selection its ticket decides
under the registered specification. Evaluated by
`sql/queries/check_selection_recorded.sql`. -/
def selectionRecorded (st : Store) (s : Study) : Bool :=
  (st.enrollments s.id).all fun e =>
    Decidable.decide (e.selected = selected s.specification e.ticket)

/-- Every admission of a study contributes one input to the accepted
prefix: its unit has an enrollment and score rows yielding its input
(`inputOf`), so that no admitted unit is dropped from the prefix the
evaluations are checked against. Stronger than `admissionsScored` under
`assigned`, whose input also needs the enrollment's arm and propensity.
Evaluated by `sql/queries/check_inputs_complete.sql`. -/
def inputsComplete (st : Store) (s : Study) : Bool :=
  Decidable.decide ((inputs st s).length = (st.admissions s.id).length)

/-- No unit of a study is both admitted and excluded. Evaluated by
`sql/queries/check_admitted_not_excluded.sql`. -/
def admittedNotExcluded (st : Store) (id : StudyId) : Bool :=
  (st.admissions id).all fun a =>
    (st.exclusions id).all fun x => Decidable.decide (x.unit ≠ a.unit)

/-- Every evaluation of a study at a prefix at least as long as one that
decides other than `continue` repeats its decision. Evaluated by
`sql/queries/check_evaluations_absorbing.sql`. -/
def evaluationsAbsorbing (st : Store) (id : StudyId) : Bool :=
  (st.evaluations id).all fun e =>
    (st.evaluations id).all fun e' =>
      Decidable.decide (e.decision = .continue) ||
        Decidable.decide (e'.prefixLength < e.prefixLength) ||
        Decidable.decide (e'.decision = e.decision)

/-- Every evaluation of a study claims a prefix of the current accepted
prefix by length and digest, its evidence is the mean of its components and,
under a constant grid, its components are the component wealths after that
prefix under the grid's rules; a predictable policy's rules are the host's,
not stored, so its components are not rechecked. Evaluated on a persisted
store by `Savi.Store.checkSql` on the rows
`sql/queries/check_evaluations_sound.sql` returns, the evaluation rows with
their components, because the digest of the canonical encoding and the
exact fold are not restated in SQL. -/
def evaluationsSound (st : Store) (s : Study) : Bool :=
  let pre := inputs st s
  (st.evaluations s.id).all fun e =>
    Decidable.decide (e.prefixLength ≤ pre.length) &&
    Decidable.decide (e.prefixDigest = digest (pre.take e.prefixLength)) &&
    Decidable.decide (e.evidence = evidenceOf e.components) &&
    (match s.specification.stakes with
      | .constantGrid _ =>
        Decidable.decide (e.components =
          s.specification.evaluateGrid (pre.take e.prefixLength))
      | .predictable _ _ => true)

/-- The study row an identity finds has as its `specification_digest` the
digest of its registered specification, and an identity that finds no study
row has no evaluation. Evaluated on a persisted store by
`Savi.Store.checkSql` on the row
`sql/queries/check_specification_digests_recorded.sql` returns, the study
row with the count of its evaluations, because the canonical encoding and
the SHA-256 of the registered specification are not restated in SQL;
`Savi.Store.checkSql` refuses an identity that finds no study row, so on a
persisted store the second clause is discharged by the foreign key
`evaluations_study_id_fkey`. -/
def specificationDigestsRecorded (st : Store) (id : StudyId) : Bool :=
  match st.study id with
  | some s => Decidable.decide (s.specificationDigest = specificationDigest s.specification)
  | none => (st.evaluations id).isEmpty

/-- Each evaluation names exactly the registered conditions. Through the
terminal prefix, or throughout an active study, its decision agrees with
the specification. A terminal pointer must name a non-continuing evaluation
of the same study. Evaluated by `sql/queries/check_evaluations_decided.sql`. -/
def evaluationsDecided (st : Store) (s : Study) : Bool :=
  let rows := st.evaluations s.id
  let agrees := fun (e : Evaluation) =>
    Decidable.decide (e.decision = s.specification.decide e.prefixLength e.evidence e.verdicts)
  rows.all (fun e => verdictsMatch s.specification.conditions e.verdicts) &&
    match s.terminalEvaluation with
    | none => rows.all agrees
    | some tid => rows.any fun t =>
      Decidable.decide (t.id = tid ∧ t.decision ≠ .continue) &&
        rows.all fun e => Decidable.decide (t.prefixLength < e.prefixLength) || agrees e

/-- Every score row of a study is nonnegative under `direct` and, under every
other design, is its own clip to the study's bound. Evaluated by
`sql/queries/check_scores_bounded.sql`. -/
def scoresBounded (st : Store) (s : Study) : Bool :=
  (st.studyScores s.id).all fun r =>
    match s.specification.design with
    | .direct => Decidable.decide (0 ≤ r.value)
    | _ => Decidable.decide (r.value = clip s.specification.bound r.value)

/-- The error budget accounts have distinct identities. Evaluated by
`sql/queries/check_budgets_distinct.sql`. -/
def budgetsDistinct (st : Store) : Bool :=
  Decidable.decide (st.errorBudgets.map ErrorBudget.id).Nodup

/-- Every error budget account has a nonnegative bound. Evaluated by
`sql/queries/check_budgets_nonneg.sql`. -/
def budgetsNonneg (st : Store) : Bool :=
  st.errorBudgets.all fun b => Decidable.decide (0 ≤ b.bound)

/-- A study naming a budget account has a charge to it for the registered
alpha. Evaluated by `sql/queries/check_charges_complete.sql`. -/
def chargesComplete (st : Store) (s : Study) : Bool :=
  match s.specification.budgetAccount with
  | none => true
  | some account => st.errorBudgetCharges.any fun c =>
    Decidable.decide (c.study = s.id ∧ c.account = account ∧ c.alpha = s.specification.alpha)

end Savi
