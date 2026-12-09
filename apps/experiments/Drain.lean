import experiments.Model
import Savi.Runtime.Preservation

/-! Enrollment-ordered admission of finalized experiment outcomes. -/

namespace Experiments

open Savi

/-- Enrollments still awaiting admission, in ordinal order. -/
def pendingEnrollments (id : StudyId) (st : Store) : List Enrollment :=
  ((st.enrollments id).mergeSort fun a b => a.ordinal ≤ b.ordinal).filter
    fun e => !st.admitted id e.unit

/-- The pending enrollments that can be admitted before the first missing outcome. -/
def drainPlan (id : StudyId) (st : Store) : List Enrollment :=
  (pendingEnrollments id st).takeWhile fun e => !(st.scores id e.unit).isEmpty

private def collectReady (st : Store) (id : StudyId) (rev : List Enrollment) :
    List Enrollment → List Enrollment
  | [] => rev.reverse
  | e :: es =>
    if st.admitted id e.unit then collectReady st id rev es
    else if (st.scores id e.unit).isEmpty then rev.reverse
    else collectReady st id (e :: rev) es

private theorem collectReady_eq (st : Store) (id : StudyId) (rev es : List Enrollment) :
    collectReady st id rev es = rev.reverse ++
      (es.filter fun e => !st.admitted id e.unit).takeWhile fun e => !(st.scores id e.unit).isEmpty := by
  induction es generalizing rev with
  | nil => simp [collectReady]
  | cons e es ih =>
    cases ha : st.admitted id e.unit <;> cases hs : (st.scores id e.unit).isEmpty <;>
      simp [collectReady, ha, hs, ih]

private def collectDrainPlan (id : StudyId) (st : Store) : List Enrollment :=
  collectReady st id [] ((st.enrollments id).mergeSort fun a b => a.ordinal ≤ b.ordinal)

/-- The compiled traversal skips admitted enrollments and stops looking up units at the first gap. -/
@[csimp] private theorem drainPlan_eq_collectDrainPlan : drainPlan = collectDrainPlan := by
  funext id st
  simp [drainPlan, pendingEnrollments, collectDrainPlan, collectReady_eq]

/-- Admit, draw an evaluation identity, and evaluate that particular prefix.
A refused admission consumes no identity. -/
def drainStepM {m : Type → Type} [Monad m] (id : StudyId) (draw : m EvaluationId)
    (unit : UnitId) (st : Store) : ExceptT Savi.Error m Store := ExceptT.mk do
  match st.admit host id unit with
  | .error err => return .error err
  | .ok (_, admitted) =>
    let eid ← draw
    return (admitted.evaluate host id [] eid).map Prod.snd

/-- The one-step transition with the evaluation identity supplied explicitly. -/
def admitThenEvaluate (id : StudyId) (unit : UnitId) (eid : EvaluationId) (st : Store) :
    Except Savi.Error Store :=
  (drainStepM (m := Id) id eid unit st).run

/-- Execute a planned prefix in order. The production caller supplies IO-backed identities. -/
def runDrainPlan {m : Type → Type} [Monad m] (id : StudyId) (draw : Enrollment → m EvaluationId)
    (st : Store) (plan : List Enrollment) : ExceptT Savi.Error m Store :=
  plan.foldlM (fun current e => drainStepM id (draw e) e.unit current) st

/-- The plan is the longest all-scored prefix of the ordinal-ordered pending enrollments. -/
theorem drainPlan_longestPrefix (id : StudyId) (st : Store) :
    (drainPlan id st <+: pendingEnrollments id st) ∧
    (∀ e ∈ drainPlan id st, !(st.scores id e.unit).isEmpty) ∧
    (∀ xs, xs <+: pendingEnrollments id st →
      (∀ e ∈ xs, !(st.scores id e.unit).isEmpty) → xs <+: drainPlan id st) := by
  refine ⟨List.takeWhile_prefix _, List.all_eq_true.mp List.all_takeWhile, ?_⟩
  intro xs hp scored
  obtain ⟨tail, h⟩ := hp
  unfold drainPlan
  rw [← h, List.takeWhile_append_of_pos scored]
  exact ⟨_, rfl⟩

/-- The actual admission plan has nondecreasing enrollment ordinals. -/
theorem drainPlan_ordered (id : StudyId) (st : Store) :
    (drainPlan id st).Pairwise (fun a b => a.ordinal ≤ b.ordinal) := by
  let le (a b : Enrollment) := decide (a.ordinal ≤ b.ordinal)
  have sorted := List.pairwise_mergeSort (le := le)
    (fun a b c hab hbc => by simpa [le] using Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    (fun a b => by simpa [le] using Nat.le_total a.ordinal b.ordinal) (st.enrollments id)
  apply List.Pairwise.sublist ((List.takeWhile_prefix _).sublist.trans List.filter_sublist)
  simpa [le] using sorted

private theorem noBaselineExclusion (s : Study) (rows : List Score) :
    Store.baselineExclusion host s rows = .ok none := by
  unfold Store.baselineExclusion
  cases s.specification.design <;> cases baselineScore? rows <;> rfl

private theorem admissionRows_after_admit {id : StudyId} {u : UnitId} {st admitted : Store}
    {rule : Option String} (hclear : st.exclusions id = [])
    (h : st.admit host id u = .ok (rule, admitted)) :
    admitted = { st with admissionRows := st.admissionRows ++ [(id, ⟨(st.admissions id).length, u⟩)] } := by
  have hu : st.excluded id u = none := Store.excluded_eq_none.mpr (by simp [hclear])
  unfold Store.admit at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rw [hu] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rw [noBaselineExclusion] at h
  split at h <;> try contradiction
  cases h
  rfl

private theorem evaluation_writes {id : StudyId} {eid : EvaluationId} {st after : Store}
    {ev : Evaluation} (hst : st.Invariant)
    (h : st.evaluate host id [] eid = .ok (ev, after)) :
    ev.prefixLength = (st.admissions id).length ∧
    let written := { st with evaluationRows := st.evaluationRows ++ [(id, ev)] }
    after = written ∨ after = written.markTerminal id eid := by
  unfold Store.evaluate at h
  split at h <;> try contradiction
  rename_i s hs
  have hlen := inputs_length hst (Store.study_eq_some hs).1
  rw [(Store.study_eq_some hs).2] at hlen
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h
  · cases h
    exact ⟨hlen, Or.inr rfl⟩
  · cases h
    exact ⟨hlen, Or.inl rfl⟩

private theorem markTerminal_spec (st : Store) (id : StudyId) (eid : EvaluationId) :
    ((st.markTerminal id eid).study id).map Study.specification =
    (st.study id).map Study.specification := by
  unfold Store.markTerminal Store.study
  simp only [List.find?_map, Option.map_map]
  simp only [Function.comp_def, apply_ite Study.id, ite_self, apply_ite Study.specification]

private theorem step_effect {id : StudyId} {u : UnitId} {eid : EvaluationId} {st after : Store}
    (hst : st.Invariant) (hclear : st.exclusions id = [])
    (h : admitThenEvaluate id u eid st = .ok after) :
    after.Invariant ∧ after.enrollmentRows = st.enrollmentRows ∧ after.scoreRows = st.scoreRows ∧
    after.exclusionRows = st.exclusionRows ∧
    (after.study id).map Study.specification = (st.study id).map Study.specification ∧
    after.admissions id = st.admissions id ++ [⟨(st.admissions id).length, u⟩] ∧
    (after.evaluations id).map Evaluation.prefixLength = (st.evaluations id).map Evaluation.prefixLength ++
      [(st.admissions id).length + 1] := by
  cases hadmit : st.admit host id u with
  | error err => simp [admitThenEvaluate, drainStepM, hadmit] at h
  | ok pair =>
    obtain ⟨rule, admitted⟩ := pair
    cases hev : admitted.evaluate host id [] eid with
    | error err => simp [admitThenEvaluate, drainStepM, hadmit, hev, Functor.map, Except.map] at h
    | ok pair =>
      obtain ⟨ev, result⟩ := pair
      simp [admitThenEvaluate, drainStepM, hadmit, hev, Functor.map, Except.map] at h
      subst result
      have haInv := hst.step (Step.admit id u hadmit)
      have heInv := haInv.step (Step.evaluate id [] eid hev)
      have hrows := admissionRows_after_admit hclear hadmit
      obtain ⟨hlen, hw⟩ := evaluation_writes haInv hev
      subst admitted
      simp [Store.admissions, Store.rowsOf_append] at hlen
      refine ⟨heInv, ?_⟩
      rcases hw with rfl | rfl
      · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
        · simp [Store.admissions, Store.rowsOf_append]
        · simp [Store.evaluations, Store.rowsOf_append, hlen, Store.admissions]
      · refine ⟨rfl, rfl, rfl, markTerminal_spec _ id eid, ?_, ?_⟩
        · simp [Store.markTerminal, Store.admissions, Store.rowsOf_append]
        · simp [Store.markTerminal, Store.evaluations, Store.rowsOf_append, hlen, Store.admissions]

/-- The admission rows for a planned prefix, numbered from the previous admission count. -/
def plannedAdmissions (start : Nat) : List Enrollment → List Admission
  | [] => []
  | e :: rest => ⟨start, e.unit⟩ :: plannedAdmissions (start + 1) rest

/-- On a valid store with no exclusions for this experiment, a successful drain appends precisely
the planned admissions and one evaluation of every new prefix, preserving the invariant, the
experiment specification, and all enrollment, score and exclusion rows. The identities supplied
to the production fold may be arbitrary provided the run succeeds. -/
theorem runDrainPlan_effect {id : StudyId} (draw : Enrollment → EvaluationId) (plan : List Enrollment)
    {st after : Store} (hst : st.Invariant) (hclear : st.exclusions id = [])
    (h : (runDrainPlan (m := Id) id draw st plan).run = .ok after) :
    after.Invariant ∧ after.enrollmentRows = st.enrollmentRows ∧ after.scoreRows = st.scoreRows ∧
    after.exclusionRows = st.exclusionRows ∧
    (after.study id).map Study.specification = (st.study id).map Study.specification ∧
    after.admissions id = st.admissions id ++ plannedAdmissions (st.admissions id).length plan ∧
    (after.evaluations id).map Evaluation.prefixLength = (st.evaluations id).map Evaluation.prefixLength ++
      List.range' ((st.admissions id).length + 1) plan.length := by
  induction plan generalizing st with
  | nil =>
    change Except.ok st = Except.ok after at h
    cases h
    exact ⟨hst, rfl, rfl, rfl, rfl, by simp [plannedAdmissions], by simp⟩
  | cons e rest ih =>
    unfold runDrainPlan at h
    rw [List.foldlM_cons, ExceptT.run_bind] at h
    cases hstep : (drainStepM (m := Id) id (draw e) e.unit st).run with
    | error err => simp [hstep] at h
    | ok next =>
      simp [hstep] at h
      obtain ⟨hnext, hen, hsc, hex, hspec, hadm, hev⟩ := step_effect hst hclear hstep
      have clearNext : next.exclusions id = [] := by
        simpa only [Store.exclusions, hex] using hclear
      obtain ⟨hafter, hEn, hSc, hEx, hSpec, hAdm, hEv⟩ := ih hnext clearNext h
      refine ⟨hafter, hEn.trans hen, hSc.trans hsc, hEx.trans hex, hSpec.trans hspec, ?_, ?_⟩
      · simp [hAdm, hadm, plannedAdmissions]
      · simp [hEv, hadm, hev, List.range'_succ, Nat.add_assoc]

end Experiments
