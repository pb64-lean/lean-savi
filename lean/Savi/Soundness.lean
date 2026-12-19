import Savi.Runtime
import Savi.Theory

/-!
# Soundness of runtime traces

The anytime Type I and error budget bounds of `Savi.Theory`, stated on the
rejections a trace of `Savi.Runtime` stores.
-/

open MeasureTheory

namespace Savi

/-! ### Sequences of operations -/

/-- Finitely many store-changing operations in sequence. -/
def Steps {Outcome : Type} (host : Host Outcome) : Store → Store → Prop :=
  Relation.ReflTransGen (Step host)

section Steps

variable {Outcome : Type} {host : Host Outcome} {st st' : Store}

/-- A sequence of operations preserves the invariant. -/
theorem Steps.invariant (h : Steps host st st') (hst : st.Invariant) : st'.Invariant := by
  induction h with
  | refl => exact hst
  | tail _ h ih => exact ih.step h

/-- A sequence of operations keeps a store with the invariant host-sound. -/
theorem Steps.hostSound (h : Steps host st st') (hst : st.Invariant)
    (hh : Store.HostSound host st) : Store.HostSound host st' := by
  induction h with
  | refl => exact hh
  | tail hsteps h ih => exact ih.step h (Steps.invariant hsteps hst)

/-- `specification_immutable` over a sequence of operations. -/
theorem Steps.specification_immutable (h : Steps host st st') {s : Study} (hs : s ∈ st.studies) :
    ∃ s' ∈ st'.studies, s'.id = s.id ∧ s'.specification = s.specification ∧
      s'.specificationDigest = s.specificationDigest ∧ s'.scoreDigest = s.scoreDigest := by
  induction h with
  | refl => exact ⟨s, hs, rfl, rfl, rfl, rfl⟩
  | tail _ h ih =>
    obtain ⟨s₁, hs₁, h1, h2, h3, h4⟩ := ih
    obtain ⟨s₂, hs₂, g1, g2, g3, g4⟩ := Savi.specification_immutable h hs₁
    exact ⟨s₂, hs₂, g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4⟩

/-- `acceptedPrefix_persists` over a sequence of operations. -/
theorem Steps.acceptedPrefix_persists (hst : st.Invariant) (h : Steps host st st')
    (id : StudyId) : acceptedPrefix (st.admissions id) <+: acceptedPrefix (st'.admissions id) := by
  induction h with
  | refl => exact List.prefix_rfl
  | tail hsteps h ih =>
    exact ih.trans (Savi.acceptedPrefix_persists (Steps.invariant hsteps hst) h id)

private theorem inputs_study_congr (st : Store) {s s' : Study} (hid : s'.id = s.id)
    (hspec : s'.specification = s.specification) : inputs st s' = inputs st s := by
  unfold inputs
  rw [hid, hspec]

/-- `inputs_persists` over a sequence of operations. -/
theorem Steps.inputs_persists (hst : st.Invariant) (h : Steps host st st') {s : Study}
    (hs : s ∈ st.studies) : inputs st s <+: inputs st' s := by
  induction h with
  | refl => exact List.prefix_rfl
  | tail hsteps h ih =>
    obtain ⟨s₁, hs₁, hid, hspec, _⟩ := Steps.specification_immutable hsteps hs
    have := Savi.inputs_persists (Steps.invariant hsteps hst) h hs₁
    rw [inputs_study_congr _ hid hspec, inputs_study_congr _ hid hspec] at this
    exact ih.trans this

/-- Every account named by a study reachable from the initial store carries its charge. -/
theorem registered_charged {budgets : List ErrorBudget}
    (h : Steps host (Store.initial budgets) st) {s : Study} (hs : s ∈ st.studies)
    {account : AccountId} (ha : s.specification.budgetAccount = some account) :
    ∃ c ∈ st.errorBudgetCharges,
      c.study = s.id ∧ c.account = account ∧ c.alpha = s.specification.alpha := by
  have hc : st.ChargesComplete := by
    clear hs
    induction h with
    | refl => exact Store.ChargesComplete.initial budgets
    | tail _ h ih => exact ih.step h
  exact hc s hs account ha

end Steps

/-! ### Storage backends -/

/-- No operation or one is a sequence of operations. -/
theorem StepOrNone.steps {Outcome : Type} {host : Host Outcome} {st st' : Store}
    (h : StepOrNone host st st') : Steps host st st' := by
  rcases h with rfl | h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h

/-- Runs of operations from a store with the invariant are a sequence of operations on it. -/
theorem Storage.Sound.steps {Outcome : Type} {host : Host Outcome} {m : Type → Type} {ε : Type}
    [Monad m] [Runtime m] {B : Storage m ε} (hB : B.Sound host) {s s' : B.State}
    (h : B.Reaches s s') (hs : (B.view s).Invariant) : Steps host (B.view s) (B.view s') := by
  rcases h with rfl | h
  · exact Relation.ReflTransGen.refl
  · induction h with
    | single hr => exact (hB.stepOrNone hs hr).steps
    | tail h hr ih => exact ih.trans (hB.stepOrNone (hB.invariant (Or.inr h) hs) hr).steps

/-! ### Traces -/

section Trace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Outcome : Type} {host : Host Outcome}
  {tr : ℕ → Ω → Store} {id : StudyId} {spec : StudySpec} {rules : List (List Input → ℚ)}

/-- A trace every store of which has the invariant and is host-sound. -/
def SoundTrace (host : Host Outcome) (tr : ℕ → Ω → Store) : Prop :=
  ∀ t ω, (tr t ω).Invariant ∧ Store.HostSound host (tr t ω)

/-- A trace from sound stores by sequences of operations is sound. -/
theorem SoundTrace.of_steps (h0 : ∀ ω, (tr 0 ω).Invariant ∧ Store.HostSound host (tr 0 ω))
    (hstep : ∀ t ω, Steps host (tr t ω) (tr (t + 1) ω)) : SoundTrace host tr := by
  intro t ω
  induction t with
  | zero => exact h0 ω
  | succ t ih => exact ⟨(hstep t ω).invariant ih.1, (hstep t ω).hostSound ih.1 ih.2⟩

/-- The study `id` of the trace is registered with `spec` and its inputs are
a prefix of the process `X`. -/
def Aligned (tr : ℕ → Ω → Store) (id : StudyId) (spec : StudySpec) (X : ℕ → Ω → Input) : Prop :=
  ∀ t ω s, (tr t ω).study id = some s →
    s.specification = spec ∧ inputs (tr t ω) s = prefixOf X (inputs (tr t ω) s).length ω

/-- The outcomes on which the trace stores a rejection of the study `id`. -/
def traceRejections (tr : ℕ → Ω → Store) (id : StudyId) : Set Ω :=
  {ω | ∃ t s e, (tr t ω).study id = some s ∧ e ∈ (tr t ω).evaluations id ∧
    e.decision = .rejectNull}

/-- A rejection returned by an evaluation between trace states belongs to the trace. -/
theorem SoundTrace.evaluate_rejectNull (htr : SoundTrace host tr) {ω : Ω} {t t' : ℕ}
    {verdicts : List Verdict} {evalId : EvaluationId} {e : Evaluation}
    (h : (tr t ω).evaluate host id verdicts evalId = .ok (e, tr t' ω))
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections tr id := by
  obtain ⟨he, s, hs⟩ := (htr t ω).1.evaluate_mem h
  exact ⟨t', s, e, hs, he, hr⟩

private theorem mem_traceRejections (htr : SoundTrace host tr) {ω : Ω} {t : ℕ}
    (h : ∃ e ∈ (tr t ω).evaluations id, e.decision = .rejectNull) :
    ω ∈ traceRejections tr id := by
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨s, hs, rfl, _⟩ := evaluation_binds_spec (htr t ω).1 id e he
  exact ⟨t, s, e, (htr t ω).1.study_of_mem hs, he, hr⟩

/-- A rejection returned by a resumption belongs to the trace. -/
theorem SoundTrace.resume_rejectNull (htr : SoundTrace host tr) {ω : Ω} {t : ℕ}
    {evalId : EvaluationId} {e : Evaluation} (h : (tr t ω).resume host id evalId = .ok e)
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections tr id :=
  mem_traceRejections htr ((htr t ω).1.resume_rejectNull h hr)

/-- A rejection read in a view or through its terminal pointer belongs to the trace. -/
theorem SoundTrace.read_rejectNull (htr : SoundTrace host tr) {ω : Ω} {t : ℕ} {v : StudyView}
    (h : (tr t ω).read id = .ok v)
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind (tr t ω).evaluation = some e ∧
        e.decision = .rejectNull) :
    ω ∈ traceRejections tr id :=
  mem_traceRejections htr ((htr t ω).1.read_rejectNull h hr)

private theorem take_prefixOf (X : ℕ → Ω → Input) {k n : ℕ} (h : k ≤ n) (ω : Ω) :
    (prefixOf X n ω).take k = prefixOf X k ω := by
  unfold prefixOf
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem exists_reject (htr : SoundTrace host tr) (hrules : host.rules? spec = some rules)
    {X : ℕ → Ω → Input} (hX : Aligned tr id spec X) {ω : Ω} (h : ω ∈ traceRejections tr id) :
    spec.Valid ∧ ∃ t s n, (tr t ω).study id = some s ∧ n ≤ (inputs (tr t ω) s).length ∧
      spec.decide n (spec.evidenceWith rules (prefixOf X n ω)) [] = .rejectNull := by
  obtain ⟨t, s, e, hs, he, hrej⟩ := h
  obtain ⟨hsmem, rfl⟩ := Store.study_eq_some hs
  obtain ⟨rfl, hin⟩ := hX t ω s hs
  obtain ⟨u, _, hle, _, hdec⟩ :=
    rejectNull_has_deciding_evaluation_rules (htr t ω).1 (htr t ω).2 hsmem hrules he hrej
  rw [hin, take_prefixOf X hle] at hdec
  exact ⟨(htr t ω).1.studiesValid s hsmem, t, s, u.prefixLength, hs, hle,
    (decide_rejectNull_iff _ _ _ _ _ _).mpr
      ⟨((decide_rejectNull_iff _ _ _ _ _ _).mp hdec).1, fun _ h => nomatch h⟩⟩

private theorem traceRejections_subset (htr : SoundTrace host tr)
    (hrules : host.rules? spec = some rules) {X : ℕ → Ω → Input} (hX : Aligned tr id spec X) :
    traceRejections tr id ⊆ rejectionSetWith spec rules X fun _ _ => [] := fun _ hω =>
  let ⟨_, _, _, n, _, _, hn⟩ := exists_reject htr hrules hX hω
  ⟨n, hn⟩

private theorem measure_traceRejections_le {μ : Measure Ω} (htr : SoundTrace host tr)
    (hrules : host.rules? spec = some rules) {X : ℕ → Ω → Input} (hX : Aligned tr id spec X)
    (h : spec.Valid → μ (rejectionSetWith spec rules X fun _ _ => []) ≤ ENNReal.ofReal spec.alpha) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha := by
  by_cases hv : spec.Valid
  · exact (measure_mono (traceRejections_subset htr hrules hX)).trans (h hv)
  · rw [Set.eq_empty_of_forall_notMem fun ω hω => hv (exists_reject htr hrules hX hω).1,
      measure_empty]
    exact zero_le

/-- Anytime Type I control of a sound trace: under the e-factor null of every
rule the host resolves over the process the study's inputs follow, the trace
stores a rejection of the study with outer measure at most `alpha`. -/
theorem anytime_typeI_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    (htr : SoundTrace host tr) (hrules : host.rules? spec = some rules) {X : ℕ → Ω → Input}
    (hX : Aligned tr id spec X)
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf spec (fun i ω => rule (prefixOf X i ω)) X)) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  measure_traceRejections_le htr hrules hX fun hs => anytime_typeI_le_rules hs hnull _

/-- `anytime_typeI_le_trace` for scored inputs under the score null. -/
theorem anytime_typeI_le_trace_score {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : SoundTrace host tr) (hrules : host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ} (hX : Aligned tr id spec (scoredInputs D))
    (hnull : ScoreNull μ F spec D) : μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  measure_traceRejections_le htr hrules hX fun hs =>
    anytime_typeI_le_score_rules hs hdesign hnull (Host.rules?_mem_bounds hrules) _

/-- `anytime_typeI_le_trace` for paired inputs under the score null. -/
theorem anytime_typeI_le_trace_paired {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : SoundTrace host tr) (hrules : host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ} (hX : Aligned tr id spec (pairedInputs D))
    (hnull : ScoreNull μ F spec D) : μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  measure_traceRejections_le htr hrules hX fun hs =>
    anytime_typeI_le_paired_rules hs hdesign hnull (Host.rules?_mem_bounds hrules) _

/-- `anytime_typeI_le_trace` for direct inputs under the e-factor null of the
host's e-factors. -/
theorem anytime_typeI_le_trace_direct {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : SoundTrace host tr) (hrules : host.rules? spec = some rules)
    {E : ℕ → Ω → ℚ} (hX : Aligned tr id spec (directInputs E))
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  measure_traceRejections_le htr hrules hX fun hs => anytime_typeI_le_direct_rules hs hnull rules _

/-! ### The assigned design -/

/-- The enrollment of the unit admitted at each position of the study `id`
carries the ticket `T` draws for that position. -/
def TicketsAligned (tr : ℕ → Ω → Store) (id : StudyId) (T : ℕ → Ω → Ticket) : Prop :=
  ∀ t ω, ∀ a ∈ (tr t ω).admissions id, ∀ e ∈ (tr t ω).enrollments id,
    e.unit = a.unit → e.ticket = T a.position ω

private theorem getElem?_filterMap_of_isSome {α β : Type} {g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (g a).isSome) → ∀ n : ℕ, (l.filterMap g)[n]? = l[n]?.bind g
  | [], _, n => by simp
  | a :: l, h, n => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a List.mem_cons_self)
    rw [List.filterMap_cons_some hb]
    cases n with
    | zero => simp [hb]
    | succ n =>
      simpa using getElem?_filterMap_of_isSome (fun x hx => h x (List.mem_cons_of_mem a hx)) n

private theorem inputs_getElem? {st : Store} (hst : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {i : ℕ} {x : Input} (h : (inputs st s)[i]? = some x) :
    ∃ a ∈ st.admissions s.id, a.position = i ∧ ∃ e ∈ st.enrollments s.id, e.unit = a.unit ∧
      inputOf s.specification.design e (st.scores s.id a.unit) = some x := by
  have hsome : ∀ a ∈ acceptedPrefix (st.admissions s.id), ((st.enrollment s.id a.unit).bind
      fun e => inputOf s.specification.design e (st.scores s.id a.unit)).isSome := by
    intro a ha
    obtain ⟨e, he, hunit, hin⟩ := hst.admissionsScored s hs a ((mem_acceptedPrefix _ a).mp ha)
    rw [← hunit, hst.enrollment_of_mem he, Option.bind_some, hunit]
    exact hin
  unfold inputs at h
  rw [getElem?_filterMap_of_isSome hsome] at h
  obtain ⟨a, ha, hx⟩ := Option.bind_eq_some_iff.mp h
  have hmem := (mem_acceptedPrefix _ a).mp (List.mem_of_getElem? ha)
  have hpos := congrArg (·[i]?) (hst.admissionsDense s.id)
  simp only [List.getElem?_map, ha, Option.map_some] at hpos
  obtain ⟨e, he, hunit, _⟩ := hst.admissionsScored s hs a hmem
  rw [← hunit, hst.enrollment_of_mem he, Option.bind_some, hunit] at hx
  refine ⟨a, hmem, ?_, e, he, hunit, hx⟩
  by_cases hi : i < (st.admissions s.id).length
  · rw [List.getElem?_range hi] at hpos
    exact Option.some.inj hpos
  · rw [List.getElem?_eq_none (by simpa using hi)] at hpos
    cases hpos

open Classical in
/-- A ticket-grid propensity, or `1 / 2` off the grid. -/
private noncomputable def gridOr (p : ℚ) : ℚ :=
  if ∃ k : ℕ, 0 < k ∧ k < 2 ^ 53 ∧ p = k / 2 ^ 53 then p else 1 / 2

private theorem gridOr_grid (p : ℚ) : ∃ k : ℕ, k ≤ Ticket.space ∧ gridOr p = k / 2 ^ 53 := by
  unfold gridOr
  split
  · rename_i h
    obtain ⟨k, _, hk, hp⟩ := h
    exact ⟨k, hk.le, hp⟩
  · exact ⟨2 ^ 52, by unfold Ticket.space; norm_num, by norm_num⟩

private theorem gridOr_floor (p : ℚ) : 1 / 2 ^ 53 ≤ gridOr p ∧ gridOr p ≤ 1 - 1 / 2 ^ 53 := by
  unfold gridOr
  split
  · rename_i h
    obtain ⟨k, hpos, hk, rfl⟩ := h
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hpos
    have h2 : (k : ℚ) ≤ 2 ^ 53 - 1 := by
      have : k + 1 ≤ 2 ^ 53 := hk
      have : ((k + 1 : ℕ) : ℚ) ≤ ((2 ^ 53 : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at this
      linarith
    constructor
    · exact div_le_div_of_nonneg_right h1 (by positivity)
    · rw [le_sub_iff_add_le, ← add_div]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
  · norm_num

/-- `anytime_typeI_le_trace` for the assigned design under uniform tickets
and the counterfactual null, the recorded tickets following `T`. -/
theorem anytime_typeI_le_trace_assigned {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : SoundTrace host tr) (hrules : host.rules? spec = some rules)
    (hdesign : spec.design = .assigned) {T : ℕ → Ω → Ticket} {A : ℕ → Ω → Arm}
    {P Yc Yb : ℕ → Ω → ℚ} (hX : Aligned tr id spec (assignedInputs A P (observedScore A Yc Yb)))
    (hT : TicketsAligned tr id T) (huniform : UniformTickets μ F T Yc Yb)
    (hTF : ∀ n, Measurable[F (n + 1)] (T n)) (hP : ∀ n, Measurable[F n] (P n))
    (hnull : CounterfactualNull μ F spec Yc Yb) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha := by
  let P' : ℕ → Ω → ℚ := fun n ω => gridOr (P n ω)
  let A' : ℕ → Ω → Arm := fun n ω => armOf (P' (n - 1) ω) (T (n - 1) ω)
  by_cases hv : spec.Valid
  swap
  · rw [Set.eq_empty_of_forall_notMem fun ω hω => hv (exists_reject htr hrules hX hω).1,
      measure_empty]
    exact zero_le
  have hex : AssignmentExogenous μ F A' P' Yc Yb :=
    AssignmentExogenous_of_uniformTickets huniform
      (fun n => (hnull.candidate_measurable n).mono (F.le _) le_rfl)
      (fun n => (hnull.baseline_measurable n).mono (F.le _) le_rfl)
      (fun n => Theory.measurable_comp_rat (hP n) gridOr) (fun n ω => gridOr_grid (P n ω)) hTF
      fun _ _ => rfl
  refine (measure_mono fun ω hω => ?_).trans
    (anytime_typeI_le_assigned_rules hv hdesign hex (f := 1 / 2 ^ 53) (by positivity)
      (fun n ω => gridOr_floor (P n ω)) hnull (Host.rules?_mem_bounds hrules) fun _ _ => [])
  obtain ⟨_, t, s, n, hs, hn, hdec⟩ := exists_reject htr hrules hX hω
  obtain ⟨hsmem, rfl⟩ := Store.study_eq_some hs
  obtain ⟨rfl, hin⟩ := hX t ω s hs
  refine ⟨n, ?_⟩
  have hpre : prefixOf (assignedInputs A' P' (observedScore A' Yc Yb)) n ω =
      prefixOf (assignedInputs A P (observedScore A Yc Yb)) n ω := by
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < (inputs (tr t ω) s).length := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn
    have hget : (inputs (tr t ω) s)[i]? =
        some (assignedInputs A P (observedScore A Yc Yb) (i + 1) ω) := by
      rw [hin, prefixOf, List.getElem?_map, List.getElem?_range hi']
      rfl
    obtain ⟨a, ha, hpos, e, he, hunit, hinput⟩ := inputs_getElem? (htr t ω).1 hsmem hget
    rw [hdesign] at hinput
    simp only [inputOf, assignedInputs, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq, Input.assigned.injEq,
      Nat.add_sub_cancel] at hinput
    obtain ⟨_, _, arm, harm, p, hp, hA, hPeq, _⟩ := hinput
    have hticket : e.ticket = T i ω := hpos ▸ hT t ω a ha e he hunit
    have hgrid : P' i ω = P i ω := by
      show gridOr (P i ω) = P i ω
      rw [← hPeq]
      exact ite_eq_left ((htr t ω).1.propensitiesOnGrid s.id e he p hp)
    have hA' : A' (i + 1) ω = A (i + 1) ω := by
      show armOf (P' i ω) (T i ω) = _
      rw [hgrid, ← hticket, ← hA, ← hPeq]
      exact ((htr t ω).1.armsFromTickets s.id e he arm p harm hp).symm
    show Input.assigned (A' (i + 1) ω) (P' i ω) (observedScore A' Yc Yb (i + 1) ω) =
      Input.assigned (A (i + 1) ω) (P i ω) (observedScore A Yc Yb (i + 1) ω)
    rw [hgrid, hA', observedScore, observedScore, hA']
  rw [hpre]
  exact hdec

/-! ### The error budget -/

/-- The number of the studies `ids` whose null holds and of which the trace
stores a rejection. -/
noncomputable def traceFalseRejectionCount {n : ℕ} (tr : ℕ → Ω → Store) (ids : Fin n → StudyId)
    (NullHolds : Fin n → Prop) (ω : Ω) : ℝ :=
  ∑ i, ({_ω | NullHolds i} ∩ traceRejections tr (ids i)).indicator 1 ω

/-- Distinct studies charged to one account have total registered level within its bound. -/
theorem sum_alpha_le_bound {st : Store} (hst : st.Invariant) {b : ErrorBudget}
    (hb : b ∈ st.errorBudgets) {ι : Type*} [Fintype ι] {ids : ι → StudyId}
    (hids : Function.Injective ids)
    {alpha : ι → ℚ} (hcharged : ∀ i, ∃ c ∈ st.errorBudgetCharges,
      c.study = ids i ∧ c.account = b.id ∧ c.alpha = alpha i) :
    ∑ i, alpha i ≤ b.bound := by
  classical
  choose c hc hstudy haccount halpha using hcharged
  have hinj : Function.Injective c := fun i j h => hids (by rw [← hstudy i, ← hstudy j, h])
  calc ∑ i, alpha i = ∑ i, (c i).alpha := Finset.sum_congr rfl fun i _ => (halpha i).symm
    _ = ∑ x ∈ Finset.univ.image c, x.alpha := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ x ∈ (st.errorBudgetCharges.filter fun x => decide (x.account = b.id)).toFinset,
        x.alpha := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ => ?_
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc i, decide_eq_true (haccount i)⟩)
      · obtain ⟨s, hs, _, _, hx⟩ :=
          hst.chargesRegistered x (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
        exact hx ▸ (hst.studiesValid s hs).alpha.1.le
    _ = st.charged b.id :=
      List.sum_toFinset _ ((List.Nodup.of_map _ hst.chargesDistinct).filter _)
    _ ≤ b.bound := hst.chargesBounded b hb

/-- Error budget of a sound trace: for studies with distinct identities
charged to the account `b` in a store of the trace, the number of false
rejections the trace stores is dominated by a measurable function whose
integral is at most the bound of `b`. -/
theorem expected_falseRejections_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    (htr : SoundTrace host tr) (specs : List StudySpec) (ids : Fin specs.length → StudyId)
    (hids : Function.Injective ids) (F : Fin specs.length → Filtration ℕ mΩ)
    (rules : Fin specs.length → List (List Input → ℚ))
    (hrules : ∀ i, host.rules? (specs.get i) = some (rules i))
    (NullHolds : Fin specs.length → Prop) (X : Fin specs.length → ℕ → Ω → Input)
    (hX : ∀ i, Aligned tr (ids i) (specs.get i) (X i))
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (specs.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i)))
    {t₀ : ℕ} {ω₀ : Ω} {b : ErrorBudget} (hb : b ∈ (tr t₀ ω₀).errorBudgets)
    (hcharged : ∀ i, ∃ c ∈ (tr t₀ ω₀).errorBudgetCharges, c.study = ids i ∧ c.account = b.id) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal (traceFalseRejectionCount tr ids NullHolds ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal b.bound := by
  have hst := (htr t₀ ω₀).1
  have hreg : ∀ i, (specs.get i).Valid ∧ ∃ c ∈ (tr t₀ ω₀).errorBudgetCharges,
      c.study = ids i ∧ c.account = b.id ∧ c.alpha = (specs.get i).alpha := by
    intro i
    obtain ⟨c, hc, hstudy, haccount⟩ := hcharged i
    obtain ⟨s, hs, hid, _, halpha⟩ := hst.chargesRegistered c hc
    have hspec := (hX i t₀ ω₀ s (by rw [← hstudy, ← hid]; exact hst.study_of_mem hs)).1
    exact ⟨hspec ▸ hst.studiesValid s hs, c, hc, hstudy, haccount, by rw [halpha, hspec]⟩
  have hsum : ∑ i, ((specs.get i).alpha : ℝ) ≤ (b.bound : ℝ) := by
    exact_mod_cast sum_alpha_le_bound hst hb hids fun i => (hreg i).2
  obtain ⟨g, hg, hle, hint⟩ := expected_falseRejections_le_rules specs F rules NullHolds X
    (fun _ _ _ => []) (fun i => (hreg i).1) hnull
  refine ⟨g, hg, fun ω => (ENNReal.ofReal_le_ofReal ?_).trans (hle ω),
    hint.trans (ENNReal.ofReal_le_ofReal hsum)⟩
  exact Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset
    (Set.inter_subset_inter_right _ (traceRejections_subset htr (hrules i) (hX i)))
    (fun _ => zero_le_one) ω

end Trace

/-! ### Traces of a storage backend -/

section Backend

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Outcome : Type} {host : Host Outcome}
  {m : Type → Type} {ε : Type} {id : StudyId} {spec : StudySpec}
  {rules : List (List Input → ℚ)}

/-- The stores of a trace of states of a backend. -/
def Storage.stores (B : Storage m ε) (states : ℕ → Ω → B.State) (t : ℕ) (ω : Ω) : Store :=
  B.view (states t ω)

variable [Monad m] [Runtime m] {B : Storage m ε} {states : ℕ → Ω → B.State}

/-- A trace of states of a backend from sound stores by runs of its operations. -/
def Storage.Trace (B : Storage m ε) (host : Host Outcome) (states : ℕ → Ω → B.State) : Prop :=
  (∀ ω, (B.view (states 0 ω)).Invariant ∧ Store.HostSound host (B.view (states 0 ω))) ∧
    ∀ t ω, B.Reaches (states t ω) (states (t + 1) ω)

namespace Storage.Sound

/-- The stores of a trace of a backend that meets the contract are a sound trace. -/
theorem soundTrace (hB : B.Sound host) (htr : B.Trace host states) :
    SoundTrace host (B.stores states) := by
  intro t ω
  induction t with
  | zero => exact htr.1 ω
  | succ t ih => exact ⟨hB.invariant (htr.2 t ω) ih.1, hB.hostSound (htr.2 t ω) ih.1 ih.2⟩

/-- A rejection returned by `evaluate` between trace states belongs to the stored study. -/
theorem evaluate_rejectNull (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t t' : ℕ} {verdicts : List Verdict} {e : Evaluation}
    (h : B.Runs (Runtime.evaluate id verdicts) (states t ω) (.ok e) (states t' ω))
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) (B.key id) := by
  have hs := hB.soundTrace htr
  have he := hB.evaluate id verdicts _ _ _ (hs t ω).1 h
  exact hs.evaluate_rejectNull (t := t) (t' := t') he.2 hr

/-- A rejection returned by `resume` at a trace state belongs to the stored study. -/
theorem resume_rejectNull (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t : ℕ} {e : Evaluation} {s' : B.State}
    (h : B.Runs (Runtime.resume id) (states t ω) (.ok e) s')
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) (B.key id) := by
  have hs := hB.soundTrace htr
  obtain ⟨_, he⟩ := hB.resumeResult id _ _ _ (hs t ω).1 h
  exact hs.resume_rejectNull (t := t) he hr

/-- A rejection in the view returned by `read` or through its terminal pointer
belongs to the stored study on the trace. -/
theorem read_rejectNull (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t : ℕ} {v : StudyView} {s' : B.State}
    (h : B.Runs (Runtime.read id) (states t ω) (.ok v) s')
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind (B.view (states t ω)).evaluation = some e ∧
        e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) (B.key id) := by
  have hs := hB.soundTrace htr
  obtain ⟨_, hv, hstudy, _, _, he, _⟩ := hB.readResult id _ _ _ (hs t ω).1 h
  rw [hstudy, he] at hr
  exact hs.read_rejectNull (t := t) hv hr

private theorem key_eq_of_study (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t : ℕ} {s : Study} (hs : (B.view (states t ω)).study id = some s) :
    B.key id = id := by
  obtain ⟨hmem, rfl⟩ := Store.study_eq_some hs
  exact hB.keyFixed _ _ (hB.soundTrace htr t ω).1 hmem

/-- Evaluating a registered identity between trace states can return a rejection
only in that identity's trace rejection event. -/
theorem evaluate_rejectNull_of_registered (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t t' : ℕ} {s : Study} {verdicts : List Verdict} {e : Evaluation}
    (hs : (B.view (states t ω)).study id = some s)
    (h : B.Runs (Runtime.evaluate id verdicts) (states t ω) (.ok e) (states t' ω))
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) id :=
  hB.key_eq_of_study htr hs ▸ hB.evaluate_rejectNull htr h hr

/-- Resuming a registered identity at a trace state can return a rejection
only in that identity's trace rejection event. -/
theorem resume_rejectNull_of_registered (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t : ℕ} {s : Study} {e : Evaluation} {s' : B.State}
    (hs : (B.view (states t ω)).study id = some s)
    (h : B.Runs (Runtime.resume id) (states t ω) (.ok e) s')
    (hr : e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) id :=
  hB.key_eq_of_study htr hs ▸ hB.resume_rejectNull htr h hr

/-- A rejection read at a registered identity, including through the terminal
pointer, belongs to that identity's trace rejection event. -/
theorem read_rejectNull_of_registered (hB : B.Sound host) (htr : B.Trace host states)
    {ω : Ω} {t : ℕ} {s : Study} {v : StudyView} {s' : B.State}
    (hs : (B.view (states t ω)).study id = some s)
    (h : B.Runs (Runtime.read id) (states t ω) (.ok v) s')
    (hr : (∃ e ∈ v.evaluations, e.decision = .rejectNull) ∨
      ∃ e, v.study.terminalEvaluation.bind (B.view (states t ω)).evaluation = some e ∧
        e.decision = .rejectNull) : ω ∈ traceRejections (B.stores states) id :=
  hB.key_eq_of_study htr hs ▸ hB.read_rejectNull htr h hr

/-- `anytime_typeI_le_trace` on the stores of a trace of a backend that meets the contract. -/
theorem anytime_typeI_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    (hB : B.Sound host) (htr : B.Trace host states) (hrules : host.rules? spec = some rules)
    {X : ℕ → Ω → Input}
    (hX : Aligned (B.stores states) id spec X)
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf spec (fun i ω => rule (prefixOf X i ω)) X)) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace (hB.soundTrace htr) hrules hX hnull

/-- `anytime_typeI_le_trace_score` on the stores of a trace of a backend that meets the contract. -/
theorem anytime_typeI_le_trace_score {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (hB : B.Sound host) (htr : B.Trace host states)
    (hrules : host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ}
    (hX : Aligned (B.stores states) id spec (scoredInputs D)) (hnull : ScoreNull μ F spec D) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_score (hB.soundTrace htr) hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_paired` on the stores of a trace of a backend that meets the
contract. -/
theorem anytime_typeI_le_trace_paired {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (hB : B.Sound host) (htr : B.Trace host states)
    (hrules : host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ}
    (hX : Aligned (B.stores states) id spec (pairedInputs D)) (hnull : ScoreNull μ F spec D) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_paired (hB.soundTrace htr) hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_direct` on the stores of a trace of a backend that meets the
contract. -/
theorem anytime_typeI_le_trace_direct {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (hB : B.Sound host) (htr : B.Trace host states)
    (hrules : host.rules? spec = some rules)
    {E : ℕ → Ω → ℚ} (hX : Aligned (B.stores states) id spec (directInputs E))
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_direct (hB.soundTrace htr) hrules hX hnull

/-- `anytime_typeI_le_trace_assigned` on the stores of a trace of a backend that meets the
contract. -/
theorem anytime_typeI_le_trace_assigned {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (hB : B.Sound host) (htr : B.Trace host states)
    (hrules : host.rules? spec = some rules)
    (hdesign : spec.design = .assigned) {T : ℕ → Ω → Ticket} {A : ℕ → Ω → Arm}
    {P Yc Yb : ℕ → Ω → ℚ}
    (hX : Aligned (B.stores states) id spec (assignedInputs A P (observedScore A Yc Yb)))
    (hT : TicketsAligned (B.stores states) id T) (huniform : UniformTickets μ F T Yc Yb)
    (hTF : ∀ n, Measurable[F (n + 1)] (T n)) (hP : ∀ n, Measurable[F n] (P n))
    (hnull : CounterfactualNull μ F spec Yc Yb) :
    μ (traceRejections (B.stores states) id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_assigned (hB.soundTrace htr) hrules hdesign hX hT huniform hTF hP
    hnull

/-- `expected_falseRejections_le_trace` on the stores of a trace of a backend that meets the
contract. -/
theorem expected_falseRejections_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hB : B.Sound host) (htr : B.Trace host states) (specs : List StudySpec)
    (ids : Fin specs.length → StudyId)
    (hids : Function.Injective ids) (F : Fin specs.length → Filtration ℕ mΩ)
    (rules : Fin specs.length → List (List Input → ℚ))
    (hrules : ∀ i, host.rules? (specs.get i) = some (rules i))
    (NullHolds : Fin specs.length → Prop) (X : Fin specs.length → ℕ → Ω → Input)
    (hX : ∀ i, Aligned (B.stores states) (ids i) (specs.get i) (X i))
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (specs.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i)))
    {t₀ : ℕ} {ω₀ : Ω} {b : ErrorBudget} (hb : b ∈ ((B.stores states) t₀ ω₀).errorBudgets)
    (hcharged : ∀ i, ∃ c ∈ ((B.stores states) t₀ ω₀).errorBudgetCharges,
      c.study = ids i ∧ c.account = b.id) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal (traceFalseRejectionCount (B.stores states) ids NullHolds ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal b.bound :=
  Savi.expected_falseRejections_le_trace (hB.soundTrace htr) specs ids hids F rules hrules NullHolds
    X hX hnull hb hcharged

end Storage.Sound

end Backend

/-! ### Traces of the in-memory runtime -/

namespace InMemory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Outcome : Type} {host : Host Outcome}
  {m : Type → Type} [Monad m] [LawfulMonad m] [TicketSource m] {tr : ℕ → Ω → Store}
  {id : StudyId} {spec : StudySpec} {rules : List (List Input → ℚ)}

/-- A trace of the in-memory runtime from sound stores by runs of its operations is sound. -/
theorem soundTrace (htr : (storage (m := m) host).Trace host tr) : SoundTrace host tr :=
  (sound host).soundTrace htr

/-- `anytime_typeI_le_trace` on a trace of the in-memory runtime. -/
theorem anytime_typeI_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ mΩ}
    (htr : (storage (m := m) host).Trace host tr) (hrules : host.rules? spec = some rules)
    {X : ℕ → Ω → Input}
    (hX : Aligned tr id spec X)
    (hnull : ∀ rule ∈ rules,
      EFactorNull μ F (efactorSeqOf spec (fun i ω => rule (prefixOf X i ω)) X)) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace (soundTrace htr) hrules hX hnull

/-- `anytime_typeI_le_trace_score` on a trace of the in-memory runtime. -/
theorem anytime_typeI_le_trace_score {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : (storage (m := m) host).Trace host tr)
    (hrules : host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ}
    (hX : Aligned tr id spec (scoredInputs D)) (hnull : ScoreNull μ F spec D) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_score (soundTrace htr) hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_paired` on a trace of the in-memory runtime. -/
theorem anytime_typeI_le_trace_paired {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : (storage (m := m) host).Trace host tr)
    (hrules : host.rules? spec = some rules)
    (hdesign : spec.design ≠ .direct) {D : ℕ → Ω → ℚ}
    (hX : Aligned tr id spec (pairedInputs D)) (hnull : ScoreNull μ F spec D) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_paired (soundTrace htr) hrules hdesign hX hnull

/-- `anytime_typeI_le_trace_direct` on a trace of the in-memory runtime. -/
theorem anytime_typeI_le_trace_direct {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : (storage (m := m) host).Trace host tr)
    (hrules : host.rules? spec = some rules)
    {E : ℕ → Ω → ℚ} (hX : Aligned tr id spec (directInputs E))
    (hnull : EFactorNull μ F fun n ω => ((E n ω : ℚ) : ℝ)) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_direct (soundTrace htr) hrules hX hnull

/-- `anytime_typeI_le_trace_assigned` on a trace of the in-memory runtime. -/
theorem anytime_typeI_le_trace_assigned {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℕ mΩ} (htr : (storage (m := m) host).Trace host tr)
    (hrules : host.rules? spec = some rules)
    (hdesign : spec.design = .assigned) {T : ℕ → Ω → Ticket} {A : ℕ → Ω → Arm}
    {P Yc Yb : ℕ → Ω → ℚ}
    (hX : Aligned tr id spec (assignedInputs A P (observedScore A Yc Yb)))
    (hT : TicketsAligned tr id T) (huniform : UniformTickets μ F T Yc Yb)
    (hTF : ∀ n, Measurable[F (n + 1)] (T n)) (hP : ∀ n, Measurable[F n] (P n))
    (hnull : CounterfactualNull μ F spec Yc Yb) :
    μ (traceRejections tr id) ≤ ENNReal.ofReal spec.alpha :=
  Savi.anytime_typeI_le_trace_assigned (soundTrace htr) hrules hdesign hX hT huniform hTF hP hnull

/-- `expected_falseRejections_le_trace` on a trace of the in-memory runtime. -/
theorem expected_falseRejections_le_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    (htr : (storage (m := m) host).Trace host tr) (specs : List StudySpec)
    (ids : Fin specs.length → StudyId)
    (hids : Function.Injective ids) (F : Fin specs.length → Filtration ℕ mΩ)
    (rules : Fin specs.length → List (List Input → ℚ))
    (hrules : ∀ i, host.rules? (specs.get i) = some (rules i))
    (NullHolds : Fin specs.length → Prop) (X : Fin specs.length → ℕ → Ω → Input)
    (hX : ∀ i, Aligned tr (ids i) (specs.get i) (X i))
    (hnull : ∀ i, NullHolds i → ∀ rule ∈ rules i, EFactorNull μ (F i)
      (efactorSeqOf (specs.get i) (fun k ω => rule (prefixOf (X i) k ω)) (X i)))
    {t₀ : ℕ} {ω₀ : Ω} {b : ErrorBudget} (hb : b ∈ (tr t₀ ω₀).errorBudgets)
    (hcharged : ∀ i, ∃ c ∈ (tr t₀ ω₀).errorBudgetCharges,
      c.study = ids i ∧ c.account = b.id) :
    ∃ g : Ω → ENNReal, Measurable g ∧
      (∀ ω, ENNReal.ofReal (traceFalseRejectionCount tr ids NullHolds ω) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal b.bound :=
  Savi.expected_falseRejections_le_trace (soundTrace htr) specs ids hids F rules hrules NullHolds X
    hX
    hnull hb hcharged

end InMemory

end Savi
