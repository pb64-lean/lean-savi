import Savi.Protocol.Moves

/-! State facts and alignment with a realization of all potential outcomes. -/

namespace Savi.Protocol

variable {O : Type} {m : Type → Type} {ε : Type} {B : Storage m ε}

/-- A score slot as read by Runtime, independent of the order of the two paired rows. -/
def slot (rows : List Score) (k : Option Arm) : Option Rat :=
  (rows.find? fun r => decide (r.arm = k)).map Score.value

/-- Map a runtime slot back to the source key, using the enrollment under assignment. -/
def sourceArm (design : Design) (e : Enrollment) (k : Option Arm) : Option Arm :=
  if design = .assigned then e.arm else k

/-- Score designs clip individual outcomes. Direct e-factors are stored unchanged. -/
def valued (A : Authority O) (spec : StudySpec) (o : O) : Rat :=
  let v := A.host.valuation.value o
  if spec.design = .direct then v else clip spec.bound v

/-- All readable score slots coincide with the authoritative delivery log. -/
def Linked (A : Authority O) (st : Store) (j : Journal O) (s : Study) (e : Enrollment) : Prop :=
  ∀ k, s.specification.design = .paired ∨ k = none →
    slot (st.scores s.id e.unit) k =
      (j.deliveredOutcomes s.id e.unit (sourceArm s.specification.design e k)).map
        (valued A s.specification)

/-- The first allocation for this unit names the exact offer and predates any disclosure
of the unit, even in another study or on a different arm. -/
def Prospective (j : Journal O) (id : StudyId) (e : Enrollment) : Prop :=
  ∃ info a, j.meta id = some info ∧ j.allocationOf id e.unit = some a ∧
    a.offer.unit = e.unit ∧ info.sourceStart ≤ a.sourceIdx ∧
    j.offers[a.sourceIdx]? = some a.offer ∧ a.deliveryCount ≤ j.deliveries.length ∧
    ∀ d ∈ j.deliveries.take a.deliveryCount, d.unit ≠ e.unit

/-- The source records arise from the corresponding runtime operations. Registration
uses the current offer count and allocation uses the actual pre-enrollment input count. -/
inductive Provenance (A : Authority O) : Store → Journal O → Prop
  | initial (budgets) : Provenance A (Store.initial budgets) {}
  | offer {st j} (prev : Provenance A st j) (x : Offer)
      (fresh : ∀ y ∈ j.offers, y.unit ≠ x.unit) :
      Provenance A st { j with offers := j.offers ++ [x] }
  | release {st j u} (prev : Provenance A st j) (fresh : u ∉ j.released) :
      Provenance A st { j with released := j.released ++ [u] }
  | register {st after j id spec} (prev : Provenance A st j)
      (op : st.register A.host id spec = .ok after) :
      Provenance A after (j.register id)
  | pause {st j id info} (prev : Provenance A st j) (found : j.meta id = some info)
      (paused : Bool) : Provenance A st (j.setMeta id { info with paused })
  | enroll {st after j id s info idx x e} (prev : Provenance A st j)
      (hs : st.study id = some s) (found : j.meta id = some info)
      (start : info.sourceStart ≤ idx) (offered : j.offers[idx]? = some x)
      (later : ∀ a ∈ info.allocations, a.sourceIdx < idx)
      (intake : x.unit ∉ j.released)
      (op : st.enroll A.host id x.unit x.data e.ticket = .ok (e, after)) :
      Provenance A after (j.allocate id info x idx (inputs st s).length)
  | score {st after j id s} (prev : Provenance A st j) (hs : st.study id = some s)
      (d : OutcomeDelivery O) (released : d.unit ∈ j.released)
      (fresh : j.deliveredOutcomes id d.unit d.arm = none)
      (op : st.score A.host id d.unit (scoreArm s.specification.design d.arm)
        (A.host.valuation.value d.outcome) = .ok after) :
      Provenance A after (j.record id d)
  | settle {st after j id u} (prev : Provenance A st j)
      (op : Store.admit A.host id u st = .ok (none, after)) : Provenance A after j
  | evaluate {st after j id vs eid ev} (prev : Provenance A st j)
      (op : st.evaluate A.host id vs eid = .ok (ev, after)) : Provenance A after j

/-- The current index is an exact projection of the chronological commitment log. -/
def Indexed (j : Journal O) : Prop :=
  ∀ id, Store.rowsOf j.commitments id = ((j.meta id).map StudyMeta.entries).getD []

/-- Runtime invariants together with the source, funding and order obligations. -/
structure Facts (A : Authority O) (st : Store) (j : Journal O) : Prop where
  /-- The backend projection satisfies all runtime invariants. -/
  invariant : st.Invariant
  /-- Stored component wealths agree with replay under the fixed host. -/
  hostSound : Store.HostSound A.host st
  /-- Every named budget has its registered charge. -/
  charges : st.ChargesComplete
  /-- Each study is funded and allows only enrollment exclusions. -/
  certified : ∀ s ∈ st.studies, CertifiedSpec s.specification
  /-- Every registered policy resolves under the active authority. -/
  rulesResolved : ∀ s ∈ st.studies, (A.host.rules? s.specification).isSome
  /-- The registered valuation is the active authority’s valuation. -/
  valuationBound : ∀ s ∈ st.studies, s.scoreDigest = A.host.valuation.digest
  /-- The journal was recorded at the corresponding runtime operations. -/
  provenance : Provenance A st j
  /-- The registration cursor and every allocation agree with the recorded commitments. -/
  indexed : Indexed j
  /-- The study index covers exactly the registered identities. -/
  registered : ∀ id, (j.meta id).isSome ↔ ∃ s ∈ st.studies, s.id = id
  /-- The allocation records track all enrollments in strictly increasing source order. -/
  increasing : ∀ id info, j.meta id = some info →
    info.allocations.map (·.offer.unit) = (st.enrollments id).map Enrollment.unit ∧
    info.allocations.Pairwise (fun a b => a.sourceIdx < b.sourceIdx)
  /-- Admissions in row and position order follow the committed roster. -/
  ordered : ∀ id, Ordered st id
  /-- Each enrollment has a prospective offer and an allocation record. -/
  prospective : ∀ id, ∀ e ∈ st.enrollments id, Prospective j id e
  /-- Every delivery belongs to a unit whose intake has closed across all studies. -/
  deliveryReleased : ∀ d ∈ j.deliveries, d.unit ∈ j.released
  /-- No delivery exists before enrollment. -/
  unseen : ∀ id u, st.enrollment id u = none → ∀ a, j.deliveredOutcomes id u a = none
  /-- Each readable score slot matches the corresponding source delivery. -/
  linked : ∀ s ∈ st.studies, ∀ e ∈ st.enrollments s.id, Linked A st j s e
  /-- Every assigned enrollment has a recorded arm. -/
  assigned : ∀ s ∈ st.studies, s.specification.design = .assigned →
    ∀ e ∈ st.enrollments s.id, e.arm.isSome

/-- The protocol invariant is checked against the actual backend projection. -/
abbrev ProtocolState.Invariant (p : ProtocolState O B) (A : Authority O) : Prop :=
  Facts A p.store p.journal

/-- Source and study histories only grow at the end. Pausing may change independently. -/
structure Extends (j k : Journal O) : Prop where
  /-- Every offer retains its index. -/
  offers : j.offers <+: k.offers
  /-- Every finalization retains its position in the shared history. -/
  deliveries : j.deliveries <+: k.deliveries
  /-- Global registration and allocation order is immutable. -/
  commitments : j.commitments <+: k.commitments
  /-- Intake never reopens for a released unit. -/
  released : ∀ u ∈ j.released, u ∈ k.released
  /-- Each registration cursor is fixed and all allocation records are retained in order. -/
  metadata : ∀ id info, j.meta id = some info → ∃ next, k.meta id = some next ∧
    next.sourceStart = info.sourceStart ∧ info.allocations <+: next.allocations

section History

variable {j k l : Journal O}

/-- With the same logged commitments, the index can differ only in pause flags. -/
theorem Indexed.unique (hj : Indexed j) (hk : Indexed k) (log : j.commitments = k.commitments)
    {id : StudyId} {info : StudyMeta} (hm : j.meta id = some info) :
    ∃ next, k.meta id = some next ∧ next.sourceStart = info.sourceStart ∧
      next.allocations = info.allocations := by
  have eq := hj id
  rw [log, hk, hm] at eq
  cases hn : k.meta id with
  | none => simp [hn, StudyMeta.entries] at eq
  | some next =>
    simp [hn, StudyMeta.entries] at eq
    exact ⟨next, rfl, eq.1, (List.map_inj_right (fun _ _ => Commitment.allocation.inj)).mp eq.2⟩

/-- Unchanged journals preserve every record. -/
theorem Extends.refl (j : Journal O) : Extends j j :=
  ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, fun _ hu => hu,
    fun _ info h => ⟨info, h, rfl, List.prefix_rfl⟩⟩

/-- Journal extension composes across successive moves. -/
theorem Extends.trans (h : Extends j k) (g : Extends k l) : Extends j l := by
  refine ⟨h.offers.trans g.offers, h.deliveries.trans g.deliveries,
    h.commitments.trans g.commitments, fun u hu => g.released u (h.released u hu), ?_⟩
  intro id info hm
  obtain ⟨mid, hm, eq, pre⟩ := h.metadata id info hm
  obtain ⟨last, hl, eq', pre'⟩ := g.metadata id mid hm
  exact ⟨last, hl, eq'.trans eq, pre.trans pre'⟩

/-- The entire allocation record, including its source index and input count, is immutable. -/
theorem Extends.allocation (h : Extends j k) {id : StudyId} {u : UnitId} {a : AllocationRecord}
    (old : j.allocationOf id u = some a) : k.allocationOf id u = some a := by
  unfold Journal.allocationOf at *
  obtain ⟨info, hm, found⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨next, hn, _, tail, eq⟩ := h.metadata id info hm
  simp only [hn, Option.bind_some, ← eq, List.find?_append, found]
  rfl

/-- First finalizations are immutable at each source key. -/
theorem Extends.outcome (h : Extends j k) {id : StudyId} {u : UnitId} {a : Option Arm} {o : O}
    (old : j.deliveredOutcomes id u a = some o) : k.deliveredOutcomes id u a = some o := by
  obtain ⟨tail, eq⟩ := h.deliveries
  unfold Journal.deliveredOutcomes at *
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp old
  rw [← eq, List.find?_append, hd]
  rfl

/-- Extension preserves both the offered data and the absence of any disclosure at allocation. -/
theorem Prospective.extend {id : StudyId} {e : Enrollment} (h : Prospective j id e)
    (g : Extends j k) : Prospective k id e := by
  obtain ⟨info, a, hm, ha, unit, start, offered, len, hidden⟩ := h
  obtain ⟨next, hn, eq, _⟩ := g.metadata _ _ hm
  refine ⟨next, a, hn, g.allocation ha, unit, eq ▸ start, ?_, Nat.le_trans len g.deliveries.length_le, ?_⟩
  · obtain ⟨tail, he⟩ := g.offers
    rw [← he, List.getElem?_append_left (List.getElem?_eq_some_iff.mp offered).choose, offered]
  · obtain ⟨tail, he⟩ := g.deliveries
    rw [← he, List.take_append_of_le_length len]
    exact hidden

/-- Appending to a fresh key changes exactly that lookup. -/
theorem Journal.delivered_record (j : Journal O) (id : StudyId) (d : OutcomeDelivery O)
    (fresh : j.deliveredOutcomes id d.unit d.arm = none) (i : StudyId) (u : UnitId)
    (a : Option Arm) :
    (j.record id d).deliveredOutcomes i u a =
      if i = id ∧ u = d.unit ∧ a = d.arm then some d.outcome else j.deliveredOutcomes i u a := by
  unfold deliveredOutcomes at *
  rw [Option.map_eq_none_iff] at fresh
  by_cases eq : i = id ∧ u = d.unit ∧ a = d.arm
  · obtain ⟨rfl, rfl, rfl⟩ := eq
    simp only [record, List.find?_append, fresh]
    simp
  · simp [record, List.find?_append, eq]

end History

variable {A : Authority O} {st : Store} {j : Journal O}

/-- An empty journal over the initial store with valid budgets satisfies the invariant. -/
theorem Facts.initial (A : Authority O) (budgets : List ErrorBudget)
    (hd : budgetsDistinct (Store.initial budgets)) (hn : budgetsNonneg (Store.initial budgets)) :
    Facts A (Store.initial budgets) {} where
  invariant := Store.Invariant.initial budgets hd hn
  hostSound := Store.HostSound.initial A.host budgets
  charges := Store.ChargesComplete.initial budgets
  certified := fun _ h => nomatch h
  rulesResolved := fun _ h => nomatch h
  valuationBound := fun _ h => nomatch h
  provenance := .initial budgets
  indexed := fun _ => rfl
  registered := fun _ => by simp [Store.initial]
  increasing := fun _ _ h => nomatch h
  ordered := fun _ => ⟨rfl, rfl, List.prefix_rfl⟩
  prospective := fun _ _ h => nomatch h
  deliveryReleased := fun _ h => nomatch h
  unseen := fun _ _ _ _ => rfl
  linked := fun _ h => nomatch h
  assigned := fun _ h => nomatch h

/-- Every registered study names an account. -/
theorem Facts.funded (h : Facts A st j) {s : Study} (hs : s ∈ st.studies) :
    s.specification.budgetAccount.isSome := by
  have hc := h.certified s hs
  rw [CertifiedSpec, Bool.and_eq_true] at hc
  exact hc.1

/-- A fixed source realization gives one potential outcome per unit and source arm. -/
abbrev Realization (O : Type) := UnitId → Option Arm → O

/-- The fixed realization agrees with all finalizations so far for the study. -/
def Consistent (j : Journal O) (id : StudyId) (f : Realization O) : Prop :=
  ∀ u a o, j.deliveredOutcomes id u a = some o → f u a = o

/-- Realized input in enrollment order. The defaults for missing assignment fields are
unreachable for registered assigned enrollments by the protocol and runtime invariants. -/
def valuedInput (A : Authority O) (spec : StudySpec) (f : Realization O) (e : Enrollment) : Input :=
  let v := fun arm => valued A spec (f e.unit arm)
  match spec.design with
  | .direct => .direct (v none)
  | .scored => .scored (v none)
  | .paired => .paired (v (some .candidate) - v (some .baseline))
  | .assigned => .assigned (e.arm.getD .baseline) (e.propensity.getD 0) (v e.arm)

private theorem slot_value {s : Study} {e : Enrollment} {f : Realization O}
    (link : Linked A st j s e) (hc : Consistent j s.id f) (k : Option Arm)
    (hk : s.specification.design = .paired ∨ k = none)
    (hv : (slot (st.scores s.id e.unit) k).isSome) :
    slot (st.scores s.id e.unit) k =
      some (valued A s.specification (f e.unit (sourceArm s.specification.design e k))) := by
  rw [link k hk] at hv ⊢
  rw [Option.isSome_map] at hv
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hv
  rw [ho, hc _ _ _ ho]
  rfl

private theorem available_value {s : Study} {e : Enrollment} {f : Realization O}
    (link : Linked A st j s e) (hc : Consistent j s.id f) (hv : (available st s e).isSome) :
    available st s e = some (valuedInput A s.specification f e) := by
  have comp := scoresComplete_of_inputOf hv
  have one := slot_value link hc none (.inr rfl)
  unfold available valuedInput
  cases hd : s.specification.design with
  | paired =>
    rw [hd] at comp
    simp only [scoresComplete, Bool.and_eq_true] at comp
    obtain ⟨hb, hc'⟩ := comp
    have b := slot_value link hc (some .baseline) (.inl hd) hb
    have c := slot_value link hc (some .candidate) (.inl hd) hc'
    simp only [sourceArm, hd, reduceCtorEq, ↓reduceIte] at b c
    change (do
      let x ← slot (st.scores s.id e.unit) (some .baseline)
      let y ← slot (st.scores s.id e.unit) (some .candidate)
      pure (Input.paired (y - x))) = _
    rw [b, c]
    rfl
  | scored | direct | assigned =>
    rw [hd] at comp
    specialize one comp
    simp only [slot, sourceArm, hd, reduceCtorEq, ↓reduceIte] at one
    simp only [available, inputOf, singleScore?, hd, one] at hv ⊢
    all_goals first | rfl | (cases ha : e.arm <;> cases hp : e.propensity <;> simp [ha, hp] at hv ⊢)

/-- Under any consistent potential outcomes the actual inputs are exactly the initial
segment of the valued committed stream, of length equal to the number of admissions. -/
theorem Facts.inputs_prefix (h : Facts A st j) {s : Study} (hs : s ∈ st.studies)
    {f : Realization O} (hc : Consistent j s.id f) :
    inputs st s = ((committedEnrollments st s.id).map (valuedInput A s.specification f)).take
      (st.admissions s.id).length := by
  have ord := h.ordered s.id
  rw [inputs_eq_available, ← List.map_take, ← ord.enrollments h.invariant]
  have aux : ∀ es : List Enrollment, es ⊆ admittedEnrollments st s.id →
      es.filterMap (available st s) = es.map (valuedInput A s.specification f) := by
    intro es
    induction es with
    | nil => intro; rfl
    | cons e es ih =>
      intro sub
      have he := sub List.mem_cons_self
      have en := he
      rw [ord.enrollments h.invariant] at en
      have link := h.linked s hs e (List.mem_filter.mp (List.mem_of_mem_take en)).1
      rw [List.filterMap_cons_some (available_value link hc (ord.complete h.invariant hs he)),
        ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)), List.map_cons]
  exact aux _ (fun _ hx => hx)

end Savi.Protocol
