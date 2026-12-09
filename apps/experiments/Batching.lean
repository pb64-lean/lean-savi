import experiments.Drain
import experiments.Outcomes

/-! Enrollment-ordered observations across transactions that record finalized outcomes. -/

namespace Experiments

open Savi

/-- A successful sequence of event batches on a fixed experiment. Each call records its
events, then executes the production drain using the evaluation identities drawn for
that call. The read-only resume after the drain has no effect on stored state. -/
inductive BatchRun (c : Catalog) (values : UnitId → Rat) (initial : Store) :
    List (List Event) → Store → Prop where
  | empty : BatchRun c values initial [] initial
  | append {batches st s events recorded duplicates after} (draw : Enrollment → EvaluationId)
      (prior : BatchRun c values initial batches st) (study : st.study c.id = some s)
      (consistent : ∀ e ∈ events, e.value = values e.unit)
      (record : recordEvents c s events st = .ok (recorded, duplicates))
      (drain : ((runDrainPlan (m := Id) c.id draw recorded (drainPlan c.id recorded)).run) = .ok after) :
      BatchRun c values initial (batches ++ [events]) after

/-- The longest initial pending prefix for which the final snapshot has a score. -/
def completedPrefix (id : StudyId) (initial final : Store) : List Enrollment :=
  (pendingEnrollments id initial).takeWhile fun e => !(final.scores id e.unit).isEmpty

private theorem pending_units_distinct {id : StudyId} {st : Store} (inv : st.Invariant) :
    ((pendingEnrollments id st).map Enrollment.unit).Nodup := by
  unfold pendingEnrollments
  apply (List.filter_sublist.map _).nodup
  exact ((List.mergeSort_perm (st.enrollments id) _).symm.map _).nodup (inv.unitsDistinct id)

private theorem pending_after_prefix (id : StudyId) (st next : Store) (ready : Enrollment → Bool)
    (roster : next.enrollments id = st.enrollments id)
    (distinct : ((pendingEnrollments id st).map Enrollment.unit).Nodup)
    (updated : ∀ u, next.admitted id u =
      (st.admitted id u || decide (u ∈ ((pendingEnrollments id st).takeWhile ready).map Enrollment.unit))) :
    pendingEnrollments id next = (pendingEnrollments id st).dropWhile ready := by
  let queued := pendingEnrollments id st
  let doneList := queued.takeWhile ready
  let remaining := queued.dropWhile ready
  have partition : doneList ++ remaining = queued := List.takeWhile_append_dropWhile
  have hu : ((doneList.map Enrollment.unit) ++ remaining.map Enrollment.unit).Nodup := by
    rw [← List.map_append, partition]
    exact distinct
  have disj := (List.pairwise_append.mp hu).2.2
  have next_eq : pendingEnrollments id next =
      queued.filter (fun e => !decide (e.unit ∈ doneList.map Enrollment.unit)) := by
    simp only [queued, pendingEnrollments, List.filter_filter, roster, updated, Bool.not_or]
    exact List.filter_congr fun e _ => Bool.and_comm _ _
  rw [next_eq, ← partition, List.filter_append]
  have dropDone : doneList.filter (fun e => !decide (e.unit ∈ doneList.map Enrollment.unit)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [List.mem_map_of_mem he]
  have keepRemaining :
      remaining.filter (fun e => !decide (e.unit ∈ doneList.map Enrollment.unit)) = remaining := by
    apply List.filter_eq_self.mpr
    intro e he
    have outside : e.unit ∉ doneList.map Enrollment.unit :=
      fun mem => disj _ mem _ (List.mem_map_of_mem he) rfl
    simp [outside]
  rw [dropDone, keepRemaining]
  rfl

private theorem takeWhile_extend (pending : List Enrollment) (old newReady : Enrollment → Bool)
    (persist : ∀ e, old e → newReady e) :
    pending.takeWhile old ++ (pending.dropWhile old).takeWhile newReady = pending.takeWhile newReady := by
  have seen : ∀ e ∈ pending.takeWhile old, newReady e := fun e he =>
    persist e (List.all_eq_true.mp List.all_takeWhile e he)
  calc
    _ = (pending.takeWhile old ++ pending.dropWhile old).takeWhile newReady :=
        (List.takeWhile_append_of_pos seen).symm
    _ = _ := by rw [List.takeWhile_append_dropWhile]

private theorem admitted_eq_mem (id : StudyId) (st : Store) (u : UnitId) :
    st.admitted id u = decide (u ∈ (st.admissions id).map Admission.unit) := by
  apply Bool.eq_iff_iff.mpr
  simp [Store.admitted, List.mem_map]

/-- Observations of an experiment after its submitted batches. The admissions and
evaluation lengths are the original ones extended through the longest completed
prefix; score lookup ignores redelivery of a unit already scored. -/
def BatchEffect (c : Catalog) (values : UnitId → Rat) (initial : Store)
    (batches : List (List Event)) (final : Store) : Prop :=
  let completed := completedPrefix c.id initial final
  let base := (initial.admissions c.id).length
  final.Invariant ∧ final.enrollmentRows = initial.enrollmentRows ∧
    final.exclusionRows = initial.exclusionRows ∧
    (final.study c.id).map Study.specification = (initial.study c.id).map Study.specification ∧
    (∀ u, final.scores c.id u =
      if initial.scores c.id u = [] ∧ u ∈ batches.flatten.map Event.unit then
        [⟨u, none, values u, false⟩] else initial.scores c.id u) ∧
    final.admissions c.id = initial.admissions c.id ++ plannedAdmissions base completed ∧
    (final.evaluations c.id).map Evaluation.prefixLength =
      (initial.evaluations c.id).map Evaluation.prefixLength ++ List.range' (base + 1) completed.length


private theorem units_planned (n : Nat) (rows : List Enrollment) :
    (plannedAdmissions n rows).map Admission.unit = rows.map Enrollment.unit := by
  induction rows generalizing n with
  | nil => rfl
  | cons e rest ih => simp [plannedAdmissions, ih]

private theorem length_planned (n : Nat) (rows : List Enrollment) :
    (plannedAdmissions n rows).length = rows.length := by
  simpa using congrArg List.length (units_planned n rows)

private theorem append_planned (n : Nat) (xs ys : List Enrollment) :
    plannedAdmissions n (xs ++ ys) =
      plannedAdmissions n xs ++ plannedAdmissions (n + xs.length) ys := by
  induction xs generalizing n with
  | nil => simp [plannedAdmissions]
  | cons e rest ih => simp [plannedAdmissions, ih, Nat.add_comm, Nat.add_left_comm]

private theorem score_lookup_append (id : StudyId) (values : UnitId → Rat) (initial st next : Store)
    (batches : List (List Event)) (events : List Event)
    (old : ∀ u, st.scores id u =
      if initial.scores id u = [] ∧ u ∈ batches.flatten.map Event.unit then
        [⟨u, none, values u, false⟩] else initial.scores id u)
    (fresh : ∀ u, next.scores id u =
      if st.scores id u = [] ∧ u ∈ events.map Event.unit then
        [⟨u, none, values u, false⟩] else st.scores id u) (u : UnitId) :
    next.scores id u =
      if initial.scores id u = [] ∧ u ∈ (batches ++ [events]).flatten.map Event.unit then
        [⟨u, none, values u, false⟩] else initial.scores id u := by
  simp only [fresh, old, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.map_append, List.mem_append]
  split <;> split <;> split <;> grind

/-- From an already drained, valid starting experiment with no exclusions, every
successful sequence of requests admits exactly the newly completed enrollment prefix and
evaluates each new prefix length once. Every unit's final score is its original score
or the unique finalized value delivered in the requests. -/
theorem batchRun_effect {c : Catalog} {values : UnitId → Rat} {initial : Store}
    {batches : List (List Event)} {final : Store} (inv : initial.Invariant)
    (clear : initial.exclusions c.id = []) (ready : drainPlan c.id initial = [])
    (run : BatchRun c values initial batches final) : BatchEffect c values initial batches final := by
  induction run with
  | empty =>
    have doneInit : completedPrefix c.id initial initial = [] := ready
    simp [BatchEffect, doneInit, inv, plannedAdmissions]
  | @append batches st s events recorded duplicates after draw prior study agree record drain ih =>
    obtain ⟨prevInv, prevRoster, prevEx, prevSpec, prevScores, prevAdmissions, prevLengths⟩ := ih
    obtain ⟨frame, lookup⟩ := recordEvents_spec c s values events st recorded duplicates study agree record
    have recInv := recordEvents_invariant c s events st recorded duplicates study prevInv record
    have recClear : recorded.exclusions c.id = [] := by
      rw [← frame]; simpa only [Store.exclusions, prevEx] using clear
    obtain ⟨valid, roster, scores, excl, spec, admits, lengths⟩ :=
      runDrainPlan_effect draw _ recInv recClear drain
    have recRoster : recorded.enrollmentRows = initial.enrollmentRows := by rw [← frame]; exact prevRoster
    have recAdm : recorded.admissions c.id = st.admissions c.id := by rw [← frame]; rfl
    have recEval : recorded.evaluations c.id = st.evaluations c.id := by rw [← frame]; rfl
    have obs : ∀ u, after.scores c.id u = recorded.scores c.id u := by
      intro u; simp only [Store.scores, Store.studyScores, scores]
    have fresh : ∀ u, recorded.scores c.id u =
      if st.scores c.id u = [] ∧ u ∈ events.map Event.unit then
        [⟨u, none, values u, false⟩] else st.scores c.id u := fun u => by simpa using lookup c.id u
    let doneList := completedPrefix c.id initial st
    let plan := drainPlan c.id recorded
    let base := (initial.admissions c.id).length
    have sizeAt : (recorded.admissions c.id).length = base + doneList.length := by
      rw [recAdm, prevAdmissions, List.length_append, length_planned]
    have remain := pending_after_prefix c.id initial recorded (fun e => !(st.scores c.id e.unit).isEmpty)
      (by simp only [Store.enrollments, recRoster]) (pending_units_distinct inv) (fun u => by
        rw [admitted_eq_mem, admitted_eq_mem, recAdm, prevAdmissions, List.map_append, units_planned]
        simp only [List.mem_append, completedPrefix]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.or_eq_true])
    have concatPlan : doneList ++ plan = completedPrefix c.id initial after := by
      dsimp only [doneList, plan, drainPlan, completedPrefix]
      rw [remain]
      simp only [obs]
      apply takeWhile_extend
      intro e he
      have present : st.scores c.id e.unit ≠ [] := by simpa using he
      simp [fresh, present]
    refine ⟨valid, roster.trans recRoster, ?_, ?_, ?_, ?_, ?_⟩
    · rw [excl, ← frame]; exact prevEx
    · rw [spec, ← frame]; exact prevSpec
    · intro u
      exact (obs u).trans (score_lookup_append c.id values initial st recorded batches events prevScores fresh u)
    · rw [← concatPlan, append_planned, admits, sizeAt, recAdm, prevAdmissions, List.append_assoc]
    · rw [← concatPlan, List.length_append, lengths, sizeAt, recEval, prevLengths, List.append_assoc]
      change _ ++ (List.range' (base + 1) doneList.length ++ List.range' (base + doneList.length + 1) plan.length) = _
      rw [show base + doneList.length + 1 = (base + 1) + doneList.length by omega,
        List.range'_append_1]

end Experiments
