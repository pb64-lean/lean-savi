import Savi.Runtime.Storage
import Savi.Store.Write

/-!
# Transitions on a load

Committed transitions on a load act on the whole store by the rows they
append. A read preserves the order of all but scores and exclusions.
Resumption checks a rebuilt evaluation's identity across the store.
-/

namespace Savi.Store

/-- The store with the appended rows after its own and the terminal marks set. -/
def Appended.apply (a : Appended) (st : Store) : Store :=
  a.terminal.foldl (fun st m => st.markTerminal m.1 m.2)
    { studies := st.studies ++ a.studies
      enrollmentRows := st.enrollmentRows ++ a.enrollments
      scoreRows := st.scoreRows ++ a.scores
      admissionRows := st.admissionRows ++ a.admissions
      exclusionRows := st.exclusionRows ++ a.exclusions
      evaluationRows := st.evaluationRows ++ a.evaluations
      errorBudgets := st.errorBudgets
      errorBudgetCharges := st.errorBudgetCharges ++ a.charges }

/-- The rows of the study `s` of `st` as a store, with the given scores and exclusions. -/
def studyRows (st : Store) (s : Study) (scores : List Score) (exclusions : List Exclusion) :
    Store :=
  { studies := [s]
    enrollmentRows := (st.enrollments s.id).map (s.id, ·)
    scoreRows := scores.map (s.id, ·)
    admissionRows := (st.admissions s.id).map (s.id, ·)
    exclusionRows := exclusions.map (s.id, ·)
    evaluationRows := (st.evaluations s.id).map (s.id, ·)
    errorBudgets := []
    errorBudgetCharges := [] }

/-- `p` is a load of the study `s` of `st`: its row and its rows of each relation, the scores
and the exclusions in any order. -/
def LoadsStudy (st : Store) (s : Study) (p : Store) : Prop :=
  st.study s.id = some s ∧ ∃ scores exclusions, scores.Perm (st.studyScores s.id) ∧
    exclusions.Perm (st.exclusions s.id) ∧ p = studyRows st s scores exclusions

/-- `p` is a load of what a registration under `account` reads of `st` when no study has its
identity: the budget of a stored account with its charges in any order, and no other row. -/
def LoadsAccount (st : Store) (account : Option AccountId) (p : Store) : Prop :=
  match account with
  | none => p = Store.initial []
  | some a =>
    match st.budget a with
    | none => p = Store.initial []
    | some b => ∃ charges,
        charges.Perm (st.errorBudgetCharges.filter fun c => Decidable.decide (c.account = a)) ∧
        p = { Store.initial [b] with errorBudgetCharges := charges }

/-- A commit of the rows a transition from `p` to `p'` appended takes `st` to `st'`: the
studies and evaluations it appended have identities new to `st`. -/
def Commits (st p p' st' : Store) : Prop :=
  (∀ s ∈ (appended p p').studies, st.study s.id = none) ∧
    (∀ x ∈ (appended p p').evaluations, st.evaluation x.2.id = none) ∧
    st' = (appended p p').apply st

/-! ### Lists -/

private theorem find?_perm {α β : Type} [DecidableEq β] {f : α → β} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) (hn : (l₂.map f).Nodup) (b : β) :
    l₁.find? (fun x => Decidable.decide (f x = b)) =
      l₂.find? (fun x => Decidable.decide (f x = b)) := by
  have hn₁ : (l₁.map f).Nodup := (h.map f).nodup_iff.mpr hn
  cases h₂ : l₂.find? (fun x => Decidable.decide (f x = b)) with
  | none =>
    rw [List.find?_eq_none] at h₂ ⊢
    exact fun x hx => h₂ x (h.mem_iff.mp hx)
  | some x =>
    have hx := List.mem_of_find?_eq_some h₂
    have hfx : f x = b := by simpa using List.find?_some h₂
    subst hfx
    exact find?_eq_some_of_nodup_map hn₁ (h.mem_iff.mpr hx)

private theorem sum_perm {l₁ l₂ : List Rat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap x y l =>
    rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← Rat.add_assoc,
      ← Rat.add_assoc, Rat.add_comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem rowsOf_map (id : StudyId) {α : Type} (l : List α) :
    rowsOf (l.map (id, ·)) id = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have := ih
    unfold rowsOf at this ⊢
    simp [this]

/-! ### The rows of a study -/

section StudyRows

variable {st : Store} {s : Study} {scores : List Score} {exclusions : List Exclusion}

private theorem studies_studyRows : (studyRows st s scores exclusions).studies = [s] := rfl

private theorem study_studyRows : (studyRows st s scores exclusions).study s.id = some s := by
  simp [studyRows, Store.study]

private theorem enrollments_studyRows :
    (studyRows st s scores exclusions).enrollments s.id = st.enrollments s.id :=
  rowsOf_map _ _

private theorem enrollment_studyRows (unit : UnitId) :
    (studyRows st s scores exclusions).enrollment s.id unit = st.enrollment s.id unit := by
  unfold Store.enrollment
  rw [enrollments_studyRows]

private theorem admissions_studyRows :
    (studyRows st s scores exclusions).admissions s.id = st.admissions s.id :=
  rowsOf_map _ _

private theorem admitted_studyRows (unit : UnitId) :
    (studyRows st s scores exclusions).admitted s.id unit = st.admitted s.id unit := by
  unfold Store.admitted
  rw [admissions_studyRows]

private theorem evaluations_studyRows :
    (studyRows st s scores exclusions).evaluations s.id = st.evaluations s.id :=
  rowsOf_map _ _

private theorem latestEvaluation_studyRows :
    (studyRows st s scores exclusions).latestEvaluation s.id = st.latestEvaluation s.id := by
  unfold Store.latestEvaluation
  rw [evaluations_studyRows]

private theorem scores_studyRows (hscores : scores.Perm (st.studyScores s.id)) (unit : UnitId) :
    ((studyRows st s scores exclusions).scores s.id unit).Perm (st.scores s.id unit) := by
  unfold Store.scores
  have : (studyRows st s scores exclusions).studyScores s.id = scores := rowsOf_map _ _
  rw [this]
  exact hscores.filter _

private theorem any_scores_studyRows (hscores : scores.Perm (st.studyScores s.id))
    (unit : UnitId) (f : Score → Bool) :
    ((studyRows st s scores exclusions).scores s.id unit).any f = (st.scores s.id unit).any f :=
  (scores_studyRows hscores unit).any_eq

private theorem find?_scores_studyRows (hst : st.Invariant)
    (hscores : scores.Perm (st.studyScores s.id)) (unit : UnitId) (arm : Option Arm) :
    ((studyRows st s scores exclusions).scores s.id unit).find?
        (fun r => Decidable.decide (r.arm = arm)) =
      (st.scores s.id unit).find? (fun r => Decidable.decide (r.arm = arm)) :=
  find?_perm (scores_studyRows hscores unit) (hst.scoresDistinct s.id unit) arm

private theorem inputOf_studyRows (hst : st.Invariant)
    (hscores : scores.Perm (st.studyScores s.id)) (design : Design) (e : Enrollment)
    (unit : UnitId) :
    inputOf design e ((studyRows st s scores exclusions).scores s.id unit) =
      inputOf design e (st.scores s.id unit) := by
  cases design <;>
    simp only [inputOf, singleScore?, baselineScore?, candidateScore?,
      find?_scores_studyRows hst hscores]

private theorem baselineExclusion_studyRows {Outcome : Type} (host : Host Outcome)
    (hst : st.Invariant) (hscores : scores.Perm (st.studyScores s.id)) (s' : Study)
    (unit : UnitId) :
    baselineExclusion host s' ((studyRows st s scores exclusions).scores s.id unit) =
      baselineExclusion host s' (st.scores s.id unit) := by
  simp only [baselineExclusion, baselineScore?, find?_scores_studyRows hst hscores]

private theorem excluded_studyRows (hst : st.Invariant)
    (hexclusions : exclusions.Perm (st.exclusions s.id)) (unit : UnitId) :
    (studyRows st s scores exclusions).excluded s.id unit = st.excluded s.id unit := by
  unfold Store.excluded
  have : (studyRows st s scores exclusions).exclusions s.id = exclusions := rowsOf_map _ _
  rw [this, find?_perm hexclusions (hst.exclusionsDistinct s.id) unit]

private theorem inputs_studyRows (hst : st.Invariant)
    (hscores : scores.Perm (st.studyScores s.id)) :
    inputs (studyRows st s scores exclusions) s = inputs st s := by
  simp only [inputs, admissions_studyRows, enrollment_studyRows, inputOf_studyRows hst hscores]

private theorem assignment_studyRows {Outcome : Type} (host : Host Outcome) (hst : st.Invariant)
    (hscores : scores.Perm (st.studyScores s.id)) (ticket : Ticket) :
    assignment host (studyRows st s scores exclusions) s ticket = assignment host st s ticket := by
  simp only [assignment, latestEvaluation_studyRows, inputs_studyRows hst hscores]

private theorem evaluation_studyRows (evalId : EvaluationId) :
    (studyRows st s scores exclusions).evaluation evalId =
      (st.evaluations s.id).find? fun e => Decidable.decide (e.id = evalId) := by
  simp only [Store.evaluation, studyRows, List.find?_map, Option.map_map]
  exact Option.map_id'

private theorem evaluation_studyRows_none {evalId : EvaluationId}
    (h : st.evaluation evalId = none) :
    (studyRows st s scores exclusions).evaluation evalId = none := by
  rw [evaluation_studyRows, List.find?_eq_none]
  intro e he
  simpa using Store.evaluation_eq_none.mp h s.id e ((Store.mem_rowsOf _ _ _).mp he)

private theorem terminalEvaluation_studyRows (hst : st.Invariant) (hs : s ∈ st.studies) :
    s.terminalEvaluation.bind (studyRows st s scores exclusions).evaluation =
      s.terminalEvaluation.bind st.evaluation := by
  cases ht : s.terminalEvaluation with
  | none => rfl
  | some tid =>
    obtain ⟨t, htmem, rfl, _⟩ := hst.terminal s hs tid ht
    have hn : ((st.evaluations s.id).map Evaluation.id).Nodup := by
      have hsub : ((st.evaluations s.id).map Evaluation.id).Sublist
          (st.evaluationRows.map fun r => r.2.id) := by
        unfold Store.evaluations rowsOf
        rw [List.map_map]
        exact List.filter_sublist.map _
      exact hsub.nodup hst.evaluationIdsDistinct
    rw [Option.bind_some, Option.bind_some, evaluation_studyRows,
      find?_eq_some_of_nodup_map hn htmem, hst.evaluation_of_mem htmem]

private theorem decisionOf_studyRows (hst : st.Invariant) (hs : s ∈ st.studies) (n : Nat)
    (ev : Rat) (verdicts : List Verdict) :
    decisionOf (studyRows st s scores exclusions) s n ev verdicts =
      decisionOf st s n ev verdicts := by
  unfold decisionOf
  rw [terminalEvaluation_studyRows hst hs]

end StudyRows

/-! ### Frames -/

section Frame

variable {Outcome : Type} {host : Host Outcome} {st st' p p' : Store} {s : Study}

private theorem register_frame {id : StudyId} {spec : StudySpec}
    (hp : LoadsAccount st spec.budgetAccount p) (hid : st.study id = none)
    (h : p.register host id spec = .ok p') :
    st.register host id spec = .ok ((appended p p').apply st) := by
  unfold LoadsAccount at hp
  revert h
  cases hacc : spec.budgetAccount with
  | none =>
    rw [hacc] at hp
    subst hp
    have hnone : Store.study (Store.initial []) id = none := rfl
    simp only [Store.register, hacc, hid, hnone]
    repeat' split
    all_goals intro h
    all_goals first | cases h | skip
    all_goals simp [appended, Appended.apply, terminalMarks, Store.initial]
  | some a =>
    rw [hacc] at hp
    cases hb : st.budget a with
    | none =>
      simp only [hb] at hp
      subst hp
      have hnone : Store.study (Store.initial []) id = none := rfl
      have hbudget : Store.budget (Store.initial []) a = none := rfl
      simp only [Store.register, hacc, hnone, hbudget]
      repeat' split
      all_goals intro h
      all_goals cases h
    | some b =>
      simp only [hb] at hp
      obtain ⟨charges, hcharges, rfl⟩ := hp
      have hnone : Store.study
          { Store.initial [b] with errorBudgetCharges := charges } id = none := rfl
      have hbudget : Store.budget
          { Store.initial [b] with errorBudgetCharges := charges } a = some b := by
        simp [Store.budget, Store.initial, (Store.budget_eq_some hb).2]
      have hcharged : Store.charged
          { Store.initial [b] with errorBudgetCharges := charges } a = st.charged a := by
        have := hcharges.filter fun c => Decidable.decide (c.account = a)
        simp only [List.filter_filter, Bool.and_self] at this
        exact sum_perm (this.map _)
      simp only [Store.register, hacc, hid, hnone, hb, hbudget, hcharged]
      repeat' split
      all_goals intro h
      all_goals first | cases h | skip
      all_goals simp [appended, Appended.apply, terminalMarks, Store.initial]

private theorem enroll_frame {unit : UnitId} {data : EnrollmentData} {ticket : Ticket}
    {e : Enrollment} (hst : st.Invariant) (hp : LoadsStudy st s p)
    (h : p.enroll host s.id unit data ticket = .ok (e, p')) :
    st.enroll host s.id unit data ticket = .ok (e, (appended p p').apply st) := by
  obtain ⟨hs, scores, exclusions, hscores, -, rfl⟩ := hp
  revert h
  simp only [Store.enroll, study_studyRows, hs, enrollment_studyRows, enrollments_studyRows,
    assignment_studyRows host hst hscores]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended, Appended.apply, terminalMarks_self]

private theorem score_frame {unit : UnitId} {arm : Option Arm} {value : Rat}
    (hp : LoadsStudy st s p) (h : p.score host s.id unit arm value = .ok p') :
    st.score host s.id unit arm value = .ok ((appended p p').apply st) := by
  obtain ⟨hs, scores, exclusions, hscores, -, rfl⟩ := hp
  revert h
  simp only [Store.score, study_studyRows, hs, enrollment_studyRows,
    any_scores_studyRows hscores]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended, Appended.apply, terminalMarks_self]

private theorem admit_frame {unit : UnitId} {r : Option String} (hst : st.Invariant)
    (hp : LoadsStudy st s p) (h : p.admit host s.id unit = .ok (r, p')) :
    st.admit host s.id unit = .ok (r, (appended p p').apply st) := by
  obtain ⟨hs, scores, exclusions, hscores, hexclusions, rfl⟩ := hp
  revert h
  simp only [Store.admit, study_studyRows, hs, enrollment_studyRows,
    excluded_studyRows hst hexclusions, admitted_studyRows, inputOf_studyRows hst hscores,
    baselineExclusion_studyRows host hst hscores, admissions_studyRows]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended, Appended.apply, terminalMarks_self]

private theorem evaluate_frame {verdicts : List Verdict} {evalId : EvaluationId}
    {e : Evaluation} (hst : st.Invariant) (hp : LoadsStudy st s p)
    (hfresh : st.evaluation evalId = none)
    (h : p.evaluate host s.id verdicts evalId = .ok (e, p')) :
    st.evaluate host s.id verdicts evalId = .ok (e, (appended p p').apply st) := by
  obtain ⟨hs, scores, exclusions, hscores, -, rfl⟩ := hp
  have hsmem := (Store.study_eq_some hs).1
  revert h
  simp only [Store.evaluate, study_studyRows, hs, evaluation_studyRows_none hfresh, hfresh,
    inputs_studyRows hst hscores, evaluations_studyRows, latestEvaluation_studyRows,
    decisionOf_studyRows hst hsmem]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals rename_i hterm
  all_goals simp [appended, Appended.apply, terminalMarks, terminalMarks_self,
    Store.markTerminal, studies_studyRows, hterm]

private theorem register_appended {id : StudyId} {spec : StudySpec}
    (h : p.register host id spec = .ok p') :
    Study.registered id spec ∈ (appended p p').studies := by
  revert h
  simp only [Store.register]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended]

private theorem evaluate_appended {id : StudyId} {verdicts : List Verdict}
    {evalId : EvaluationId} {e : Evaluation}
    (h : p.evaluate host id verdicts evalId = .ok (e, p')) :
    (id, e) ∈ (appended p p').evaluations := by
  revert h
  simp only [Store.evaluate]
  repeat' split
  all_goals intro h
  all_goals first | cases h | skip
  all_goals simp [appended, Store.markTerminal]

variable {id : StudyId} {unit : UnitId}

/-- A committed registration on a load of the account is the registration on the store. -/
theorem Commits.register {spec : StudySpec} (hc : Commits st p p' st')
    (hp : LoadsAccount st spec.budgetAccount p) (h : p.register host id spec = .ok p') :
    st.register host id spec = .ok st' := by
  obtain ⟨hstudies, -, rfl⟩ := hc
  exact register_frame hp (hstudies _ (register_appended h)) h

/-- A committed enrollment on a load of the study is the enrollment on the store. -/
theorem Commits.enroll {data : EnrollmentData} {ticket : Ticket} {e : Enrollment}
    (hc : Commits st p p' st') (hst : st.Invariant) (hp : LoadsStudy st s p)
    (h : p.enroll host s.id unit data ticket = .ok (e, p')) :
    st.enroll host s.id unit data ticket = .ok (e, st') := by
  obtain ⟨-, -, rfl⟩ := hc
  exact enroll_frame hst hp h

/-- A committed score on a load of the study is the score on the store. -/
theorem Commits.score {arm : Option Arm} {value : Rat} (hc : Commits st p p' st')
    (hp : LoadsStudy st s p) (h : p.score host s.id unit arm value = .ok p') :
    st.score host s.id unit arm value = .ok st' := by
  obtain ⟨-, -, rfl⟩ := hc
  exact score_frame hp h

/-- A committed admission on a load of the study is the admission on the store. -/
theorem Commits.admit {r : Option String} (hc : Commits st p p' st') (hst : st.Invariant)
    (hp : LoadsStudy st s p) (h : p.admit host s.id unit = .ok (r, p')) :
    st.admit host s.id unit = .ok (r, st') := by
  obtain ⟨-, -, rfl⟩ := hc
  exact admit_frame hst hp h

/-- A committed evaluation on a load of the study is the evaluation on the store. -/
theorem Commits.evaluate {verdicts : List Verdict} {evalId : EvaluationId} {e : Evaluation}
    (hc : Commits st p p' st') (hst : st.Invariant) (hp : LoadsStudy st s p)
    (h : p.evaluate host s.id verdicts evalId = .ok (e, p')) :
    st.evaluate host s.id verdicts evalId = .ok (e, st') := by
  obtain ⟨-, hevaluations, rfl⟩ := hc
  have hfresh : st.evaluation e.id = none := hevaluations _ (evaluate_appended h)
  rw [(Store.evaluate_row h).1] at hfresh
  exact evaluate_frame hst hp hfresh h

/-- Resumption on a load returns the result on the store when a rebuilt
evaluation has a fresh identity across the store. -/
theorem LoadsStudy.resume {evalId : EvaluationId} {e : Evaluation} (hp : LoadsStudy st s p)
    (hst : st.Invariant) (h : p.resume host s.id evalId = .ok e)
    (hfresh : (p.evaluation e.id).isNone → st.evaluation e.id = none) :
    st.resume host s.id evalId = .ok e := by
  obtain ⟨hs, scores, exclusions, hscores, -, rfl⟩ := hp
  rcases Store.resume_identity study_studyRows h with ⟨hl, hlen, hdigest⟩ | ⟨rfl, hnone⟩
  · simp only [latestEvaluation_studyRows, inputs_studyRows hst hscores] at hl hlen hdigest
    simpa only [Store.resume, study_studyRows, hs, latestEvaluation_studyRows,
      inputs_studyRows hst hscores, hl, hlen, hdigest, and_self, ↓reduceIte] using h
  · have hf := hfresh (by rw [hnone]; rfl)
    simpa only [Store.resume, study_studyRows, hs, latestEvaluation_studyRows,
      inputs_studyRows hst hscores, terminalEvaluation_studyRows hst (Store.study_eq_some hs).1,
      hnone, hf] using h

/-- A read on a load agrees with a read on the store up to the order of scores and exclusions. -/
theorem LoadsStudy.read {v : StudyView} (hp : LoadsStudy st s p) (h : p.read s.id = .ok v) :
    ∃ v₀, st.read s.id = .ok v₀ ∧ v.Perm v₀ := by
  obtain ⟨hs, scores, exclusions, hscores, hexclusions, rfl⟩ := hp
  simp only [Store.read, study_studyRows, hs] at h ⊢
  cases h
  refine ⟨_, rfl, rfl, enrollments_studyRows, admissions_studyRows, evaluations_studyRows, ?_, ?_⟩
  · unfold Store.studyScores
    rw [studyRows, rowsOf_map]
    exact hscores
  · unfold Store.exclusions
    rw [studyRows, rowsOf_map]
    exact hexclusions

omit Outcome host in
/-- A load of a study reads as the store does at the study: the study row
and its enrollments, admissions and evaluations in their order and, from a
store with the invariant, the exclusion of each unit, the input each design
reads from the scores of a unit and the inputs of the accepted prefix. -/
theorem LoadsStudy.reads (hp : LoadsStudy st s p) :
    p.study s.id = some s ∧ p.enrollments s.id = st.enrollments s.id ∧
      p.admissions s.id = st.admissions s.id ∧ p.evaluations s.id = st.evaluations s.id ∧
      (st.Invariant →
        (∀ unit, p.excluded s.id unit = st.excluded s.id unit) ∧
        (∀ design e unit, inputOf design e (p.scores s.id unit) =
          inputOf design e (st.scores s.id unit)) ∧
        inputs p s = inputs st s) := by
  obtain ⟨-, scores, exclusions, hscores, hexclusions, rfl⟩ := hp
  exact ⟨study_studyRows, enrollments_studyRows, admissions_studyRows, evaluations_studyRows,
    fun hst => ⟨excluded_studyRows hst hexclusions, inputOf_studyRows hst hscores,
      inputs_studyRows hst hscores⟩⟩

end Frame

end Savi.Store
