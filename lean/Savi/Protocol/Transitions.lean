import Savi.Protocol.Invariant

/-! Preservation at the refinement boundary of the runtime operations. -/

namespace Savi.Protocol

variable {O : Type} {A : Authority O} {st after : Store} {j : Journal O} {id : StudyId}

/-- Future input and ticket streams can be indexed by a single growing roster. -/
def KeepsCommitments (st after : Store) : Prop :=
  ∀ id, committedEnrollments st id <+: committedEnrollments after id

private theorem keeps (en : after.enrollmentRows = st.enrollmentRows)
    (ex : after.exclusionRows = st.exclusionRows) : KeepsCommitments st after := by
  intro i
  simp only [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions, en, ex]
  exact List.prefix_rfl

/-- An unused source identity extends the immutable offer history. -/
theorem Facts.offer (h : Facts A st j) (x : Offer) (fresh : ∀ y ∈ j.offers, y.unit ≠ x.unit) :
    Facts A st { j with offers := j.offers ++ [x] } := by
  have ext : Extends j { j with offers := j.offers ++ [x] } :=
    { Extends.refl j with offers := List.prefix_append _ _ }
  exact { h with provenance := .offer h.provenance x fresh
                 prospective := fun i e he => (h.prospective i e he).extend ext }

/-- Closing intake preserves the invariant over the same store and retains all prior releases. -/
theorem Facts.release (h : Facts A st j) (u : UnitId) :
    Facts A st (j.releaseUnit u) ∧ Extends j (j.releaseUnit u) ∧ u ∈ (j.releaseUnit u).released := by
  unfold Journal.releaseUnit
  split
  · exact ⟨h, .refl j, by assumption⟩
  · rename_i fresh
    have ext : Extends j { j with released := j.released ++ [u] } :=
      { Extends.refl j with released := fun _ hu => List.mem_append_left _ hu }
    exact ⟨{ h with
      provenance := .release h.provenance fresh
      deliveryReleased := fun d hd => ext.released _ (h.deliveryReleased d hd) },
      ext, List.mem_append_right _ List.mem_cons_self⟩

private theorem set_extends {info : StudyMeta}
    (same : ∀ old, j.meta id = some old → info.sourceStart = old.sourceStart ∧
      old.allocations <+: info.allocations) : Extends j (j.setMeta id info) := by
  refine { Extends.refl j with metadata := ?_ }
  intro i old hm
  by_cases eq : i = id
  · subst i
    exact ⟨info, by simp [Journal.setMeta], same old hm⟩
  · exact ⟨old, by simp [Journal.setMeta, eq, hm], rfl, List.prefix_rfl⟩

/-- Pausing or continuing changes no commitment or allocation record. -/
theorem Facts.pause (h : Facts A st j) {info : StudyMeta} (hm : j.meta id = some info) (paused : Bool) :
    Facts A st (j.setMeta id { info with paused }) ∧ Extends j (j.setMeta id { info with paused }) := by
  have ext : Extends j (j.setMeta id { info with paused }) := by
    apply set_extends
    intro old ho
    cases hm.symm.trans ho
    exact ⟨rfl, List.prefix_rfl⟩
  refine ⟨{ h with provenance := .pause h.provenance hm paused
                   indexed := ?_, registered := ?_, increasing := ?_
                   prospective := fun i e he => (h.prospective i e he).extend ext }, ext⟩
  · intro i
    by_cases eq : i = id
    · subst i; simp [Journal.setMeta, h.indexed id, hm, StudyMeta.entries]
    · simp [Journal.setMeta, eq, h.indexed i]
  · intro i
    rw [← h.registered]
    by_cases eq : i = id <;> simp [Journal.setMeta, eq, hm]
  · intro i m hi
    by_cases eq : i = id
    · subst i
      simp [Journal.setMeta] at hi
      subst m
      exact h.increasing id info hm
    · exact h.increasing i m (by simpa [Journal.setMeta, eq] using hi)

private theorem registration {spec : StudySpec}
    (op : st.register A.host id spec = .ok after) :
    st.study id = none ∧ (A.host.rules? spec).isSome ∧ spec.scoreDigest = A.host.valuation.digest ∧
    after.studies = st.studies ++ [Study.registered id spec] ∧
    after.enrollmentRows = st.enrollmentRows ∧ after.exclusionRows = st.exclusionRows ∧
    after.admissionRows = st.admissionRows ∧ after.scoreRows = st.scoreRows := by
  unfold Store.register at op
  repeat' split at op
  all_goals cases op
  all_goals
    refine ⟨by assumption, Option.isSome_iff_exists.mpr ⟨_, by assumption⟩, ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    exact Decidable.byContradiction (by assumption)

/-- A fresh, funded, enrollment-only registration starts at the current cursor. -/
theorem Facts.register (h : Facts A st j) {spec : StudySpec} (policy : CertifiedSpec spec)
    (op : st.register A.host id spec = .ok after) :
    Facts A after (j.register id) ∧
    Extends j (j.register id) ∧ KeepsCommitments st after := by
  have step := Step.register id spec op
  obtain ⟨fresh, resolved, bound, studies, en, ex, ad, sc⟩ := registration op
  have absent : j.meta id = none := by
    apply Option.not_isSome_iff_eq_none.mp
    rw [h.registered]
    rintro ⟨s, hs, eq⟩
    exact Store.study_eq_none.mp fresh s hs eq
  have ext : Extends j (j.register id) :=
    { set_extends (j := j) (id := id) (info := { sourceStart := j.sourceCursor })
        (fun _ ho => by simp [absent] at ho) with commitments := List.prefix_append _ _ }
  refine ⟨?_, ext, keeps en ex⟩
  have old : ∀ i, ∀ e ∈ st.enrollments i, i ≠ id := by
    intro i e he
    obtain ⟨s, hs, hid⟩ := h.invariant.enrollmentsRegistered i e ((Store.mem_rowsOf _ _ _).mp he)
    exact fun eq => Store.study_eq_none.mp fresh s hs (hid.trans eq)
  refine {
    invariant := h.invariant.step step
    hostSound := h.hostSound.step step h.invariant
    charges := h.charges.step step
    certified := ?_, rulesResolved := ?_, valuationBound := ?_
    provenance := .register h.provenance op
    deliveryReleased := h.deliveryReleased
    indexed := ?_, registered := ?_, increasing := ?_
    ordered := ?_, prospective := ?_, unseen := ?_, linked := ?_, assigned := ?_ }
  · rw [studies]
    exact List.forall_mem_append.mpr ⟨h.certified, by simpa [Study.registered] using policy⟩
  · rw [studies]
    exact List.forall_mem_append.mpr ⟨h.rulesResolved, by simpa [Study.registered] using resolved⟩
  · rw [studies]
    exact List.forall_mem_append.mpr ⟨h.valuationBound, by simpa [Study.registered] using bound⟩
  · intro i
    by_cases eq : i = id
    · subst i
      simp [Journal.register, Journal.setMeta, Store.rowsOf_append, h.indexed id, absent,
        StudyMeta.entries]
    · simp [Journal.register, Journal.setMeta, Store.rowsOf_append, h.indexed i, eq, Ne.symm eq]
  · intro i
    rw [studies]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left, ← h.registered, Journal.register, Journal.setMeta, Study.registered]
    by_cases eq : i = id
    · simp [eq]
    · simp [eq, Ne.symm eq]
  · intro i m hm
    simp only [Store.enrollments, en]
    by_cases eq : i = id
    · subst i
      simp [Journal.register, Journal.setMeta] at hm
      subst m
      have empty : st.enrollments id = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun e he => old id e he rfl
      change [] = (st.enrollments id).map Enrollment.unit ∧ _
      exact ⟨by rw [empty]; rfl, .nil⟩
    · exact h.increasing i m (by simpa [Journal.register, Journal.setMeta, eq] using hm)
  · simpa only [Ordered, committedEnrollments, Store.admissions, Store.enrollments,
      Store.excluded, Store.exclusions, en, ad, ex] using h.ordered
  · intro i e he
    simp only [Store.enrollments, en] at he
    exact (h.prospective i e he).extend ext
  · simpa only [Store.enrollment, Store.enrollments, en, Journal.register, Journal.setMeta,
      Journal.deliveredOutcomes] using h.unseen
  · intro s hs e he
    simp only [Store.enrollments, en] at he
    rw [studies] at hs
    rcases List.mem_append.mp hs with hs | hs
    · simpa only [Linked, Store.scores, Store.studyScores, sc, Journal.register, Journal.setMeta,
        Journal.deliveredOutcomes] using h.linked s hs e he
    · exact absurd (congrArg Study.id (List.mem_singleton.mp hs)) (old s.id e he)
  · intro s hs hd e he
    simp only [Store.enrollments, en] at he
    rw [studies] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h.assigned s hs hd e he
    · exact absurd (congrArg Study.id (List.mem_singleton.mp hs)) (old s.id e he)

private theorem assignment_arm {s : Study} {t : Ticket} {a : Option Arm} {p : Option Rat}
    (valid : s.specification.Valid) (ha : Store.assignment A.host st s t = .ok (a, p))
    (hd : s.specification.design = .assigned) : a.isSome := by
  unfold Store.assignment at ha
  rw [ite_eq_left ⟨Or.inl hd, valid.allocation hd⟩] at ha
  split at ha <;> cases ha
  rfl

private theorem enrollment {s : Study} {u : UnitId} {data : EnrollmentData} {e : Enrollment}
    (hi : st.Invariant) (hs : st.study id = some s)
    (op : st.enroll A.host id u data e.ticket = .ok (e, after)) :
    st.enrollment id u = none ∧ e.unit = u ∧
    (s.specification.design = .assigned → e.arm.isSome) ∧
    after.studies = st.studies ∧ after.scoreRows = st.scoreRows ∧
    after.admissionRows = st.admissionRows ∧
    (∀ i, after.enrollments i = st.enrollments i ++ if id = i then [e] else []) ∧
    (∀ i, ∀ x ∈ st.enrollments i, after.excluded i x.unit = st.excluded i x.unit) := by
  generalize ht : e.ticket = t at op
  unfold Store.enroll at op
  simp only [hs] at op
  split at op <;> try contradiction
  split at op <;> try contradiction
  rename_i fresh
  split at op <;> try contradiction
  rename_i a p alloc
  have ha := assignment_arm (hi.studiesValid s (Store.study_eq_some hs).1) alloc
  have old := Store.enrollment_eq_none.mp fresh
  split at op
  · cases op
    exact ⟨fresh, rfl, ha, rfl, rfl, rfl, fun _ => Store.rowsOf_append _ _ _, fun _ _ _ => rfl⟩
  · split at op <;> try contradiction
    cases op
    refine ⟨fresh, rfl, ha, rfl, rfl, rfl, fun _ => Store.rowsOf_append _ _ _, ?_⟩
    intro i x hx
    by_cases eq : id = i
    · subst i
      simp [Store.excluded, Store.exclusions, Store.rowsOf_append, List.find?_append,
        (old x hx).symm]
    · simp [Store.excluded, Store.exclusions, Store.rowsOf_append, eq]

private theorem no_scores (hi : st.Invariant) {u : UnitId} (fresh : st.enrollment id u = none) :
    st.scores id u = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨hr, hu⟩ := Store.mem_scores.mp hr
  obtain ⟨x, hx, eq, _⟩ := hi.scoresEnrolled id r hr
  exact Store.enrollment_eq_none.mp fresh x hx (eq.trans hu)

/-- Enrollment during intake records the allocation length, extends the eligible roster only at its
end and cannot introduce a score for the new unit. -/
theorem Facts.enroll (h : Facts A st j) {s : Study} {u : UnitId} {idx : Nat}
    {data : EnrollmentData} {e : Enrollment} (hs : st.study id = some s)
    {info : StudyMeta} (hm : j.meta id = some info)
    (start : info.sourceStart ≤ idx) (offered : j.offers[idx]? = some ⟨u, data⟩)
    (later : ∀ a ∈ info.allocations, a.sourceIdx < idx)
    (intake : u ∉ j.released)
    (op : st.enroll A.host id u data e.ticket = .ok (e, after)) :
    Facts A after (j.allocate id info ⟨u, data⟩ idx (inputs st s).length) ∧
    Extends j (j.allocate id info ⟨u, data⟩ idx (inputs st s).length) ∧ KeepsCommitments st after := by
  have step := Step.enroll id u data e.ticket op
  obtain ⟨fresh, unit, arm, studies, sc, ad, en, ex⟩ := enrollment h.invariant hs op
  have pre : KeepsCommitments st after := by
    intro i
    unfold committedEnrollments
    rw [en, List.filter_append]
    have eq := List.filter_congr (l := st.enrollments i)
      (p := fun x => x.selected && (after.excluded i x.unit).isNone)
      (q := fun x => x.selected && (st.excluded i x.unit).isNone)
      (fun x hx => by rw [ex i x hx])
    rw [eq]
    exact List.prefix_append _ _
  let a : AllocationRecord := ⟨⟨u, data⟩, idx, (inputs st s).length, j.deliveries.length⟩
  let next := { info with allocations := info.allocations ++ [a] }
  have indexExt : Extends j (j.setMeta id next) := by
    apply set_extends
    intro old ho
    cases hm.symm.trans ho
    exact ⟨rfl, List.prefix_append _ _⟩
  have ext : Extends j (j.allocate id info ⟨u, data⟩ idx (inputs st s).length) :=
    { indexExt with commitments := List.prefix_append _ _ }
  refine ⟨?_, ext, pre⟩
  have seq := h.increasing id info hm
  refine {
    invariant := h.invariant.step step
    hostSound := h.hostSound.step step h.invariant
    charges := h.charges.step step
    certified := by rw [studies]; exact h.certified
    rulesResolved := by rw [studies]; exact h.rulesResolved
    valuationBound := by rw [studies]; exact h.valuationBound
    provenance := .enroll h.provenance hs hm start offered later intake op
    deliveryReleased := h.deliveryReleased
    indexed := ?_, registered := ?_, increasing := ?_
    ordered := ?_, prospective := ?_, unseen := ?_, linked := ?_, assigned := ?_ }
  · intro i
    by_cases eq : i = id
    · subst i
      simp [Journal.allocate, Journal.setMeta, Store.rowsOf_append, h.indexed id, hm,
        StudyMeta.entries]
    · simp [Journal.allocate, Journal.setMeta, Store.rowsOf_append, h.indexed i, eq, Ne.symm eq]
  · intro i
    rw [studies, ← h.registered]
    by_cases eq : i = id <;> simp [Journal.allocate, Journal.setMeta, eq, hm]
  · intro i m hi
    rw [en]
    by_cases eq : i = id
    · subst i
      have eq : next = m := by simpa [Journal.setMeta] using
        (show (j.setMeta id next).meta id = some m from hi)
      subst m
      constructor
      · simp [next, a, seq.1, unit]
      · exact List.pairwise_append.mpr ⟨seq.2, by simp, fun x hx b hb => by
          rw [List.mem_singleton.mp hb]; exact later x hx⟩
    · simp only [Ne.symm eq, ↓reduceIte, List.append_nil]
      exact h.increasing i m (by simpa [Journal.allocate, Journal.setMeta, eq] using hi)
  · intro i
    have adm : after.admissions i = st.admissions i := by simp only [Store.admissions, ad]
    unfold Ordered
    rw [adm]
    exact ⟨(h.ordered i).1, (h.ordered i).2.1, (h.ordered i).2.2.trans ((pre i).map _)⟩
  · intro i x hx
    rw [en] at hx
    rcases List.mem_append.mp hx with old | new
    · exact (h.prospective i x old).extend ext
    · split at new <;> try contradiction
      rename_i eq
      subst i
      rw [List.mem_singleton.mp new]
      have none : (info.allocations.find? fun b => b.offer.unit == u) = none := by
        apply List.find?_eq_none.mpr
        intro b hb eq
        have mem := List.mem_map_of_mem (f := fun b : AllocationRecord => b.offer.unit) hb
        rw [seq.1, beq_iff_eq.mp eq] at mem
        obtain ⟨y, hy, hu⟩ := List.mem_map.mp mem
        exact Store.enrollment_eq_none.mp fresh y hy hu
      change Prospective (j.allocate id info ⟨u, data⟩ idx (inputs st s).length) id e
      refine ⟨next, a, by simp [Journal.allocate, Journal.setMeta, next, a], ?_, unit.symm, start, offered, Nat.le_refl _, ?_⟩
      · simp [Journal.allocationOf, Journal.allocate, Journal.setMeta, List.find?_append, none, unit, a]
      · change ∀ d ∈ j.deliveries.take j.deliveries.length, d.unit ≠ e.unit
        rw [List.take_length, unit]
        exact fun d hd eq => intake (eq ▸ h.deliveryReleased d hd)
  · intro i v hv
    apply h.unseen
    apply Store.enrollment_eq_none.mpr
    intro x hx
    apply Store.enrollment_eq_none.mp hv x
    rw [en]
    exact List.mem_append_left _ hx
  · intro t ht x hx
    rw [studies] at ht
    rw [en] at hx
    rcases List.mem_append.mp hx with old | new
    · simpa only [Linked, Store.scores, Store.studyScores, sc, Journal.allocate, Journal.setMeta,
        Journal.deliveredOutcomes]
        using h.linked t ht x old
    · split at new <;> try contradiction
      rename_i eq
      rw [List.mem_singleton.mp new]
      have empty : after.scores id u = [] := by
        simpa only [Store.scores, Store.studyScores, sc] using no_scores h.invariant fresh
      intro k _
      change slot (after.scores t.id e.unit) k = (j.deliveredOutcomes t.id e.unit _).map _
      simp only [← eq, unit, empty, h.unseen id u fresh]
      rfl
  · intro t ht hd x hx
    rw [studies] at ht
    rw [en] at hx
    rcases List.mem_append.mp hx with old | new
    · exact h.assigned t ht hd x old
    · split at new <;> try contradiction
      rename_i eq
      have same := eq_of_nodup_map h.invariant.studiesDistinct ht (Store.study_eq_some hs).1
        (eq.symm.trans (Store.study_eq_some hs).2.symm)
      rw [same] at hd
      rw [List.mem_singleton.mp new]
      exact arm hd

/-- Fixed roster and decision history between actor moves. -/
def Fixed (st after : Store) : Prop :=
  after.studies = st.studies ∧ after.enrollmentRows = st.enrollmentRows ∧
  after.exclusionRows = st.exclusionRows ∧ after.evaluationRows = st.evaluationRows

private theorem score_effect {s : Study} {d : OutcomeDelivery O} (hs : st.study id = some s)
    (op : st.score A.host id d.unit (scoreArm s.specification.design d.arm)
      (A.host.valuation.value d.outcome) = .ok after) :
    Fixed st after ∧ after.admissionRows = st.admissionRows ∧
    ∃ r : Score, r.unit = d.unit ∧ r.arm = scoreArm s.specification.design d.arm ∧
      r.value = valued A s.specification d.outcome ∧
      after.scoreRows = st.scoreRows ++ [(id, r)] := by
  unfold Store.score at op
  simp only [hs] at op
  repeat' split at op
  all_goals cases op
  all_goals
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, _, rfl, rfl, ?_, rfl⟩
    simp_all only [valued, ↓reduceIte]

private theorem slot_append (hi : after.Invariant) {r : Score}
    (sc : after.scoreRows = st.scoreRows ++ [(id, r)]) (i : StudyId) (u : UnitId) (k : Option Arm) :
    slot (after.scores i u) k =
      if i = id ∧ u = r.unit ∧ k = r.arm then some r.value else slot (st.scores i u) k := by
  by_cases eq : i = id
  · subst i
    by_cases hu : u = r.unit
    · subst u
      have rows : after.scores id r.unit = st.scores id r.unit ++ [r] := by
        simp [Store.scores, Store.studyScores, sc, Store.rowsOf_append]
      have nd := hi.scoresDistinct id r.unit
      rw [rows, List.map_append, List.nodup_append] at nd
      have fresh : (st.scores id r.unit).find? (fun x => decide (x.arm = r.arm)) = none := by
        apply List.find?_eq_none.mpr
        intro x hx
        simpa using nd.2.2 _ (List.mem_map_of_mem hx) r.arm (by simp)
      by_cases hk : k = r.arm
      · simp [slot, rows, hk, List.find?_append, fresh]
      · simp [slot, rows, hk, Ne.symm hk, List.find?_append]
    · simp [Store.scores, Store.studyScores, sc, Store.rowsOf_append, hu, Ne.symm hu]
  · simp [Store.scores, Store.studyScores, sc, Store.rowsOf_append, eq, Ne.symm eq]

private theorem slot_matches {design : Design} {e : Enrollment} {a k : Option Arm}
    (ok : matchingArm design e a) (hk : design = .paired ∨ k = none) :
    (k = scoreArm design a) ↔ sourceArm design e k = a := by
  cases design <;> simp [matchingArm, sourceArm, scoreArm] at ok hk ⊢ <;> simp_all

/-- A successful score after release for the checked source arm stores its authoritative value and
leaves the fixed roster and evaluation history unchanged. -/
theorem Facts.score (h : Facts A st j) {s : Study} {e : Enrollment} {d : OutcomeDelivery O}
    (hs : st.study id = some s) (he : st.enrollment id d.unit = some e)
    (released : d.unit ∈ j.released) (ok : accepts st s e d.arm)
    (fresh : j.deliveredOutcomes id d.unit d.arm = none)
    (op : st.score A.host id d.unit (scoreArm s.specification.design d.arm)
      (A.host.valuation.value d.outcome) = .ok after) :
    Facts A after (j.record id d) ∧ Fixed st after := by
  have step := Step.score _ _ _ _ op
  have hi := h.invariant.step step
  obtain ⟨fixed, ad, r, u, arm, value, sc⟩ := score_effect hs op
  have ⟨studies, en, ex, _⟩ := fixed
  refine ⟨{
    invariant := hi
    hostSound := h.hostSound.step step h.invariant
    charges := h.charges.step step
    certified := by rw [studies]; exact h.certified
    rulesResolved := by rw [studies]; exact h.rulesResolved
    valuationBound := by rw [studies]; exact h.valuationBound
    provenance := .score h.provenance hs d released fresh op
    deliveryReleased := List.forall_mem_append.mpr
      ⟨h.deliveryReleased, by simpa [Journal.record] using released⟩
    indexed := h.indexed
    registered := by rw [studies]; exact h.registered
    increasing := ?_, ordered := ?_, prospective := ?_, unseen := ?_, linked := ?_, assigned := ?_
  }, fixed⟩
  · simpa only [Store.enrollments, en, Journal.record] using h.increasing
  · simpa only [Ordered, committedEnrollments, Store.admissions, Store.enrollments,
      Store.excluded, Store.exclusions, en, ad, ex] using h.ordered
  · intro i x hx
    simp only [Store.enrollments, en] at hx
    exact (h.prospective _ _ hx).extend
      { Extends.refl j with deliveries := List.prefix_append _ _ }
  · intro i v hv a
    simp only [Store.enrollment, Store.enrollments, en] at hv
    rw [j.delivered_record id d fresh]
    split
    · rename_i eq
      rw [eq.1, eq.2.1] at hv
      cases he.symm.trans hv
    · exact h.unseen i v hv a
  · intro t ht x hx k hk
    rw [studies] at ht
    simp only [Store.enrollments, en] at hx
    rw [slot_append hi sc, u, arm, value, h.linked t ht x hx k hk]
    rw [j.delivered_record id d fresh]
    by_cases eq : t.id = id ∧ x.unit = d.unit
    · have ts := eq_of_nodup_map h.invariant.studiesDistinct ht (Store.study_eq_some hs).1
        (eq.1.trans (Store.study_eq_some hs).2.symm)
      subst t
      have xe : x = e := by
        have found := h.invariant.enrollment_of_mem hx
        rw [eq.1, eq.2, he] at found
        exact (Option.some.inj found).symm
      subst x
      rw [accepts, Bool.and_eq_true] at ok
      simp only [eq.1, eq.2, true_and, slot_matches ok.2 hk]
      split <;> rfl
    · rw [ite_eq_right (fun a => eq ⟨a.1, a.2.1⟩), ite_eq_right (fun a => eq ⟨a.1, a.2.1⟩)]
  · simpa only [studies, Store.enrollments, en] using h.assigned

private theorem evaluation {vs : List Verdict} {eid : EvaluationId} {ev : Evaluation}
    (op : st.evaluate A.host id vs eid = .ok (ev, after)) :
    after.enrollmentRows = st.enrollmentRows ∧ after.exclusionRows = st.exclusionRows ∧
    after.admissionRows = st.admissionRows ∧ after.scoreRows = st.scoreRows ∧
    ∀ t ∈ after.studies, ∃ s ∈ st.studies, t.id = s.id ∧ t.specification = s.specification := by
  unfold Store.evaluate at op
  iterate 4 split at op <;> try contradiction
  dsimp only at op
  split at op <;> try contradiction
  split at op
  all_goals cases op
  · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨s, hs, by split <;> rfl, by split <;> rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun t ht => ⟨t, ht, rfl, rfl⟩⟩

/-- Evaluation may mark a study terminal but cannot alter its commitments. -/
theorem Facts.evaluate (h : Facts A st j) {vs : List Verdict} {eid : EvaluationId} {ev : Evaluation}
    (op : st.evaluate A.host id vs eid = .ok (ev, after)) :
    Facts A after j ∧ KeepsCommitments st after := by
  have step := Step.evaluate _ _ _ op
  obtain ⟨en, ex, ad, sc, prev⟩ := evaluation op
  refine ⟨?_, keeps en ex⟩
  refine {
    invariant := h.invariant.step step
    hostSound := h.hostSound.step step h.invariant
    charges := h.charges.step step
    certified := ?_, rulesResolved := ?_, valuationBound := ?_
    provenance := .evaluate h.provenance op
    deliveryReleased := h.deliveryReleased
    indexed := h.indexed, registered := ?_, increasing := ?_
    ordered := ?_, prospective := ?_, unseen := ?_, linked := ?_, assigned := ?_ }
  · intro t ht
    obtain ⟨s, hs, _, spec⟩ := prev t ht
    rw [spec]
    exact h.certified s hs
  · intro t ht
    obtain ⟨s, hs, _, spec⟩ := prev t ht
    rw [spec]
    exact h.rulesResolved s hs
  · intro t ht
    obtain ⟨s, hs, _, spec⟩ := prev t ht
    rw [(h.invariant.step step).scoreDigests t ht, spec, ← h.invariant.scoreDigests s hs]
    exact h.valuationBound s hs
  · intro i
    rw [h.registered]
    constructor
    · rintro ⟨s, hs, eq⟩
      obtain ⟨t, ht, hid, _⟩ := specification_immutable step hs
      exact ⟨t, ht, hid.trans eq⟩
    · rintro ⟨t, ht, eq⟩
      obtain ⟨s, hs, hid, _⟩ := prev t ht
      exact ⟨s, hs, hid.symm.trans eq⟩
  · simpa only [Store.enrollments, en] using h.increasing
  · simpa only [Ordered, committedEnrollments, Store.admissions, Store.enrollments,
      Store.excluded, Store.exclusions, en, ad, ex] using h.ordered
  · simpa only [Store.enrollments, en] using h.prospective
  · simpa only [Store.enrollment, Store.enrollments, en] using h.unseen
  · intro t ht
    obtain ⟨s, hs, eq, spec⟩ := prev t ht
    simpa only [Linked, Store.scores, Store.studyScores, sc, Store.enrollments, en, eq, spec]
      using h.linked s hs
  · intro t ht
    obtain ⟨s, hs, eq, spec⟩ := prev t ht
    simpa only [Store.enrollments, en, eq, spec] using h.assigned s hs

end Savi.Protocol
