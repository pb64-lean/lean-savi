import Savi.Protocol.Settlement

/-! Refinement of successful moves on any sound backend. -/

namespace Savi.Protocol

variable {O : Type} {A : Authority O} {m : Type → Type} {ε : Type} {B : Storage m ε}
  {p q : ProtocolState O B} {r : Reply} {id : StudyId}

/-- Only these two actor requests may return a status for this study. -/
def RequestsStatus (move : Move O) (id : StudyId) : Prop :=
  move = .actor (.inspect id) ∨ ∃ vs, move = .actor (.submitVerdicts id vs)

/-- A status reply binds the requested key to its registered study, evaluations and receipt. -/
def StatusSound (move : Move O) (st : Store) : Reply → Prop
  | .status i status ev receipt => RequestsStatus move i ∧
      ∃ s, st.study i = some s ∧ status = s.status ∧
        (∀ e, ev = some e → e ∈ st.evaluations i) ∧ receipt = issueReceipt s (st.evaluations i)
  | _ => True

/-- The delivery update shared by new and duplicate observations. -/
def Journal.finalize (j : Journal O) (id : StudyId) (d : OutcomeDelivery O) : Journal O :=
  if (j.deliveredOutcomes id d.unit d.arm).isSome then j else j.record id d

private theorem extends_finalize (j : Journal O) (id : StudyId) (d : OutcomeDelivery O) :
    Extends j (j.finalize id d) := by
  unfold Journal.finalize
  split
  · exact .refl j
  · exact { Extends.refl j with deliveries := List.prefix_append _ _ }

variable [Monad m] [Runtime m]

private theorem fixed_key (sound : B.Sound A.host) (h : p.Invariant A)
    {s : Study} (hs : p.store.study id = some s) : B.key id = id := by
  obtain ⟨mem, rfl⟩ := Store.study_eq_some hs
  exact sound.keyFixed _ _ h.invariant mem

/-- Release closes intake for the unit and preserves the backend verbatim. -/
theorem release_effect (h : p.Invariant A) {u : UnitId}
    (run : ProtocolStep A p (.trusted (.release u)) r q) :
    q.Invariant A ∧ Extends p.journal q.journal ∧ q.backend = p.backend ∧
      u ∈ q.journal.released ∧ r = .done := by
  obtain ⟨rfl, rfl⟩ := run
  obtain ⟨inv, ext, released⟩ := h.release u
  exact ⟨inv, ext, rfl, released, rfl⟩

/-- Successful finalization requires prior release and preserves the invariant.
A new delivery appends to `journal.deliveries`. A duplicate leaves the journal unchanged. -/
theorem finalize_effect (sound : B.Sound A.host) (h : p.Invariant A) (d : OutcomeDelivery O)
    (run : ProtocolStep A p (.trusted (.finalizeOutcome id d.unit d.arm d.outcome)) r q) :
    q.Invariant A ∧ Fixed p.store q.store ∧ q.journal = p.journal.finalize id d ∧
      d.unit ∈ p.journal.released ∧ r = .done := by
  simp only [ProtocolStep, plan, trustedPlan, finalizePlan] at run
  split at run <;> try exact False.elim run
  rename_i s e hs he
  split at run <;> try exact False.elim run
  rename_i allowed
  obtain ⟨released, ok⟩ := allowed
  split at run
  · rename_i old
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨h, ⟨rfl, rfl, rfl, rfl⟩, by rw [Journal.finalize, ite_eq_left old], released, rfl⟩
  · rename_i fresh
    obtain ⟨x, b, call, rfl, rfl⟩ := run
    have op : p.store.score A.host (B.key id) d.unit (scoreArm s.specification.design d.arm)
        (A.host.valuation.value d.outcome) = .ok (B.view b) :=
      sound.score _ _ _ _ _ _ _ h.invariant call
    rw [fixed_key sound h hs] at op
    obtain ⟨inv, fixed⟩ := h.score (d := d) hs he released ok (Option.not_isSome_iff_eq_none.mp fresh) op
    exact ⟨inv, fixed, by rw [Journal.finalize, ite_eq_right fresh], released, rfl⟩

/-- Actual settlement preserves the invariant and journal, and drains to the first gap. -/
theorem settle_effect (sound : B.Sound A.host) (h : p.Invariant A) {s : Study}
    (hs : p.store.study id = some s)
    (run : ProtocolStep A p (.trusted (.settlePrefix id)) r q) :
    q.Invariant A ∧ Fixed p.store q.store ∧ q.journal = p.journal ∧
      Settled q.store s ∧ r = .done := by
  simp only [ProtocolStep, plan, trustedPlan, hs, Plan.Runs] at run
  obtain ⟨inv, fixed, settled⟩ := Drain.settles sound h hs run.1
  exact ⟨by unfold ProtocolState.Invariant; rw [run.2.2]; exact inv, fixed, run.2.2, settled, run.2.1⟩

private theorem submit (sound : B.Sound A.host) (h : p.Invariant A) {vs : List Verdict}
    (run : ProtocolStep A p (.actor (.submitVerdicts id vs)) r q) :
    q.Invariant A ∧ Extends p.journal q.journal ∧
      KeepsCommitments p.store q.store ∧
      StatusSound (.actor (.submitVerdicts id vs) : Move O) q.store r := by
  simp only [ProtocolStep, plan, actorPlan] at run
  split at run <;> try exact False.elim run
  rename_i registered
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp registered
  obtain ⟨e, b, call, reply, state⟩ := run
  have op : e.verdicts.Perm vs ∧
      p.store.evaluate A.host (B.key id) e.verdicts e.id = .ok (e, B.view b) :=
    sound.evaluate _ _ _ _ _ h.invariant call
  rw [fixed_key sound h hs] at op
  obtain ⟨mem, t, ht⟩ := h.invariant.evaluate_mem op.2
  simp only [ht] at reply state
  subst r q
  obtain ⟨inv, keeps⟩ := h.evaluate op.2
  exact ⟨inv, .refl _, keeps,
    Or.inr ⟨vs, rfl⟩, t, ht, rfl, fun _ he => Option.some.inj he ▸ mem, rfl⟩

private theorem inspect (sound : B.Sound A.host) (h : p.Invariant A)
    (run : ProtocolStep A p (.actor (.inspect id)) r q) :
    q.Invariant A ∧ Extends p.journal q.journal ∧
      KeepsCommitments p.store q.store ∧
      StatusSound (.actor (.inspect id) : Move O) q.store r := by
  simp only [ProtocolStep, plan, actorPlan] at run
  split at run <;> try exact False.elim run
  rename_i registered
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp registered
  obtain ⟨v, b, call, rfl, rfl⟩ := run
  have same : B.view b = p.store := sound.read _ _ _ _ call
  obtain ⟨w, hw, perm⟩ := sound.readResult _ _ _ _ h.invariant call
  rw [fixed_key sound h hs] at hw
  change p.store.read id = .ok w at hw
  simp only [Store.read, hs, Except.ok.injEq] at hw
  subst w
  have study : v.study = s := perm.1
  have evals : v.evaluations = p.store.evaluations id := perm.2.2.2.1
  change Facts A (B.view b) p.journal ∧ Extends p.journal p.journal ∧
    KeepsCommitments p.store (B.view b) ∧
      StatusSound (.actor (.inspect id) : Move O) (B.view b)
        (.status id v.study.status (p.store.latestEvaluation id) (issueReceipt v.study v.evaluations))
  rw [same, study, evals]
  exact ⟨h, .refl _, fun _ => List.prefix_rfl,
    Or.inl rfl, s, hs, rfl, fun _ he => Store.latestEvaluation_mem he, rfl⟩

private theorem fixed_keeps {st after : Store} (fixed : Fixed st after) :
    KeepsCommitments st after := by
  intro i
  simp only [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions,
    fixed.2.1, fixed.2.2.1]
  exact List.prefix_rfl

/-- A successful request used this exact offer before release, returned the backend
enrollment and appended the pre-enrollment input count to its allocation history. -/
theorem ProtocolStep.request (sound : B.Sound A.host) (h : p.Invariant A)
    {u : UnitId} {idx : Nat} {data : EnrollmentData}
    (run : ProtocolStep A p (.actor (.requestEnrollment id u idx data)) r q) :
    ∃ s e info, p.store.study id = some s ∧ p.journal.meta id = some info ∧
      info.paused = false ∧ info.sourceStart ≤ idx ∧ p.journal.offers[idx]? = some ⟨u, data⟩ ∧
      (∀ a ∈ info.allocations, a.sourceIdx < idx) ∧ u ∉ p.journal.released ∧
      p.store.enroll A.host id u data e.ticket = .ok (e, q.store) ∧ r = .enrolled e ∧
      q.journal = p.journal.allocate id info ⟨u, data⟩ idx (inputs p.store s).length := by
  simp only [ProtocolStep, plan, actorPlan] at run
  split at run <;> try exact False.elim run
  rename_i s info hs hm
  split at run <;> try exact False.elim run
  rename_i allowed
  obtain ⟨e, b, call, rfl, rfl⟩ := run
  have op : p.store.enroll A.host (B.key id) u data e.ticket = .ok (e, B.view b) :=
    sound.enroll _ _ _ _ _ _ h.invariant call
  rw [fixed_key sound h hs] at op
  obtain ⟨active, start, offered, later, intake⟩ := allowed
  exact ⟨s, e, info, hs, hm, active, start, offered, later, intake, op, rfl, rfl⟩

/-- Every actor and trusted move preserves the invariant and the immutable history.
Both actor operations returning status bind it to the post-store under the requested key. -/
theorem ProtocolStep.sound (sound : B.Sound A.host) (h : p.Invariant A) {move : Move O}
    (run : ProtocolStep A p move r q) :
    q.Invariant A ∧ Extends p.journal q.journal ∧
      KeepsCommitments p.store q.store ∧ StatusSound move q.store r := by
  cases move with
  | actor a =>
    cases a with
    | register spec =>
      simp only [ProtocolStep, plan, actorPlan] at run
      split at run <;> try exact False.elim run
      rename_i policy
      obtain ⟨i, b, call, rfl, rfl⟩ := run
      obtain ⟨inv, ext, keeps⟩ := h.register (id := i) (after := B.view b) policy
        (sound.register _ _ _ _ h.invariant call)
      exact ⟨inv, ext, keeps, trivial⟩
    | requestEnrollment i u idx data =>
      obtain ⟨s, e, info, hs, hm, _, start, offered, later, intake, op, rfl, eq⟩ := run.request sound h
      obtain ⟨inv, ext, keeps⟩ := h.enroll hs hm start offered later intake op
      unfold ProtocolState.Invariant
      rw [eq]
      exact ⟨inv, ext, keeps, trivial⟩
    | pause i | continueStudy i =>
      simp only [ProtocolStep, plan, actorPlan, pausePlan] at run
      split at run <;> try exact False.elim run
      rename_i s info hs hm
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨(h.pause hm _).1, (h.pause hm _).2, fun _ => List.prefix_rfl, trivial⟩
    | submitVerdicts _ _ => exact submit sound h run
    | inspect _ => exact inspect sound h run
  | trusted t =>
    cases t with
    | offer u data =>
      simp only [ProtocolStep, plan, trustedPlan] at run
      split at run <;> try exact False.elim run
      rename_i fresh
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨h.offer ⟨u, data⟩ (by simpa using fresh),
        { Extends.refl p.journal with offers := List.prefix_append _ _ },
        fun _ => List.prefix_rfl, trivial⟩
    | release u =>
      obtain ⟨inv, ext, same, _, rfl⟩ := release_effect h run
      exact ⟨inv, ext, by unfold ProtocolState.store; rw [same]; exact fun _ => List.prefix_rfl,
        trivial⟩
    | finalizeOutcome i u a o =>
      obtain ⟨inv, fixed, eq, _, rfl⟩ := finalize_effect sound h ⟨u, a, o⟩ run
      exact ⟨inv, by rw [eq]; exact extends_finalize _ _ _, fixed_keeps fixed, trivial⟩
    | settlePrefix i =>
      cases hs : p.store.study i with
      | none => simp [ProtocolStep, plan, trustedPlan, hs, Plan.Runs] at run
      | some s =>
        obtain ⟨inv, fixed, eq, _, rfl⟩ := settle_effect sound h hs run
        rw [eq]
        exact ⟨inv, .refl _,
          fixed_keeps fixed, trivial⟩

/-- Source indices never move backwards. -/
theorem ProtocolStep.cursor_mono (sound : B.Sound A.host) (h : p.Invariant A) {move : Move O}
    (run : ProtocolStep A p move r q) : p.journal.sourceCursor ≤ q.journal.sourceCursor :=
  (run.sound sound h).2.1.offers.length_le

/-- A finite successful history, including the replies observed at each move. -/
inductive ProtocolSteps (A : Authority O) :
    ProtocolState O B → List (Move O × Reply) → ProtocolState O B → Prop
  | nil {p : ProtocolState O B} : ProtocolSteps A p [] p
  | cons {p q z : ProtocolState O B} {move : Move O} {r : Reply} {rest} (first : ProtocolStep A p move r q)
      (tail : ProtocolSteps A q rest z) : ProtocolSteps A p ((move, r) :: rest) z

/-- Every successful history preserves the invariant, the entire journal history and
the prefix of existing commitments. -/
theorem ProtocolSteps.sound (sound : B.Sound A.host) (h : p.Invariant A) {events}
    (run : ProtocolSteps A p events q) :
    q.Invariant A ∧ Extends p.journal q.journal ∧ KeepsCommitments p.store q.store := by
  induction run with
  | nil => exact ⟨h, .refl _, fun _ => List.prefix_rfl⟩
  | cons first _ ih =>
    obtain ⟨inv, ext, keeps, _⟩ := first.sound sound h
    obtain ⟨inv', ext', keeps'⟩ := ih inv
    exact ⟨inv', ext.trans ext', fun i => (keeps i).trans (keeps' i)⟩

/-- Release permanently closes enrollment in every study, even if no outcome ever arrives. -/
theorem ProtocolSteps.no_enrollment_after_release (sound : B.Sound A.host) (h : p.Invariant A) {events}
    (run : ProtocolSteps A p events q) {u : UnitId} (released : u ∈ p.journal.released)
    {idx : Nat} {data : EnrollmentData} {z : ProtocolState O B} :
    ¬ ProtocolStep A q (.actor (.requestEnrollment id u idx data)) r z := by
  intro request
  obtain ⟨inv, ext, _⟩ := run.sound sound h
  obtain ⟨_, _, _, _, _, _, _, _, _, intake, _⟩ := request.request sound inv
  exact intake (ext.released u released)

/-- Once any arm has been disclosed anywhere in the journal, no study may enroll
that unit after any further successful history. -/
theorem ProtocolSteps.no_reuse (sound : B.Sound A.host) (h : p.Invariant A) {events}
    (run : ProtocolSteps A p events q) {d : Delivery O} (seen : d ∈ p.journal.deliveries)
    {idx : Nat} {data : EnrollmentData} {z : ProtocolState O B} :
    ¬ ProtocolStep A q (.actor (.requestEnrollment id d.unit idx data)) r z :=
  run.no_enrollment_after_release sound h (h.deliveryReleased d seen)

end Savi.Protocol
