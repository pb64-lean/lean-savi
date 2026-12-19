import Savi.Protocol.Steps

/-! Receipt verification against the deciding row and its funded prefix. -/

namespace Savi.Protocol

variable {O : Type} {A : Authority O} {st : Store} {j : Journal O}
  {id : StudyId} {c : Receipt} {s : Study}

/-- Replayable bindings of a rejection. The evaluation must itself decide rejection
on its prefix. A later repetition is insufficient. -/
def Receipt.Valid (c : Receipt) (A : Authority O) (st : Store) (id : StudyId) : Prop :=
  c.study = id ∧ ∃ s t, st.study id = some s ∧ t ∈ st.evaluations id ∧
    c.specificationDigest = Savi.specificationDigest s.specification ∧
    s.terminalEvaluation = some c.evaluation ∧ t.id = c.evaluation ∧
    t.decision = .rejectNull ∧ s.scoreDigest = s.specification.scoreDigest ∧
    s.scoreDigest = A.host.valuation.digest ∧ t.evidence = evidenceOf t.components ∧
    (∃ rules, A.host.rules? s.specification = some rules ∧
      t.components = s.specification.evaluate rules ((inputs st s).take t.prefixLength)) ∧
    verdictsMatch s.specification.conditions t.verdicts ∧
    s.specification.decide t.prefixLength t.evidence t.verdicts = .rejectNull ∧
    c.prefixLength = t.prefixLength ∧ c.prefixLength ≤ (inputs st s).length ∧
    c.prefixDigest = t.prefixDigest ∧ c.prefixDigest = digest ((inputs st s).take c.prefixLength) ∧
    ((acceptedPrefix (st.admissions id)).map Admission.unit).take c.prefixLength =
      ((committedEnrollments st id).map Enrollment.unit).take c.prefixLength ∧
    s.specification.budgetAccount = some c.account ∧
    (∃ charge ∈ st.errorBudgetCharges, charge.study = id ∧ charge.account = c.account ∧
      charge.alpha = s.specification.alpha) ∧
    ∃ b ∈ st.errorBudgets, b.id = c.account ∧ st.charged c.account ≤ b.bound

private theorem issued {rows : List Evaluation} (hc : issueReceipt s rows = some c) :
    ∃ t ∈ rows, s.terminalEvaluation = some t.id ∧ t.decision = .rejectNull ∧
      ∃ a, s.specification.budgetAccount = some a ∧
        c = ⟨s.id, s.specificationDigest, t.id, t.prefixLength, t.prefixDigest, a⟩ := by
  unfold issueReceipt at hc
  obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨tid, ht, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨t, he, hc⟩ := Option.bind_eq_some_iff.mp hc
  have eq : t.id = tid := by simpa using List.find?_some he
  subst tid
  by_cases reject : t.decision = .rejectNull
  · refine ⟨t, List.mem_of_find?_eq_some he, ht, reject, a, ha, ?_⟩
    simpa [guard, reject] using hc.symm
  · simp [guard, reject] at hc
    cases hc

/-- The returned receipt names the original deciding evaluation, the exact committed
prefix and a recorded charge on an account within its bound. The deciding components
replay under rules resolved by the authority with the registered valuation digest. -/
theorem Facts.receipt (h : Facts A st j) (hs : st.study id = some s)
    (hc : issueReceipt s (st.evaluations id) = some c) : c.Valid A st id := by
  obtain ⟨mem, rfl⟩ := Store.study_eq_some hs
  obtain ⟨t, ht, terminal, reject, a, ha, rfl⟩ := issued hc
  have hi := h.invariant
  have dec := hi.evaluationsDecided s mem
  rw [terminal] at dec
  obtain ⟨x, hx, hxid, _, decideAt⟩ := dec
  have xt : x = t := by
    apply Option.some.inj
    rw [← hi.evaluation_of_mem hx, ← hi.evaluation_of_mem ht, hxid]
  subst x
  obtain ⟨len, dig⟩ := hi.evaluationsPrefix s mem t ht
  obtain ⟨charge, charged, study, account, alpha⟩ := h.charges s mem a ha
  obtain ⟨b, hb, bid⟩ := hi.chargesAccounts charge charged
  have ba := bid.trans account
  obtain ⟨rules, hr⟩ := Option.isSome_iff_exists.mp (h.rulesResolved s mem)
  refine ⟨rfl, s, t, hs, ht, hi.specificationDigests s mem, terminal, rfl, reject,
    hi.scoreDigests s mem, h.valuationBound s mem, hi.evaluationsEvidence s.id t ht,
    ⟨rules, hr, h.hostSound s mem rules hr t ht⟩,
    hi.evaluationsVerdicts s mem t ht, (decideAt t ht (Nat.le_refl _)).symm.trans reject,
    rfl, len, rfl, dig, ?_, ha, ⟨charge, charged, study, account, alpha⟩,
    b, hb, ba, ?_⟩
  · rw [inputs_length hi mem] at len
    simp only [(h.ordered s.id).exactPrefix, List.take_take, Nat.min_eq_left len]
  · change st.charged a ≤ b.bound
    rw [← ba]
    exact hi.chargesBounded b hb

/-- A stored rejection always yields a receipt, including at a later repeating prefix. -/
theorem Facts.rejection_issued (h : Facts A st j) (hs : s ∈ st.studies) {e : Evaluation}
    (he : e ∈ st.evaluations s.id) (hr : e.decision = .rejectNull) :
    (issueReceipt s (st.evaluations s.id)).isSome := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h.funded hs)
  cases ht : s.terminalEvaluation with
  | none =>
    have := h.invariant.active s hs ht e he
    rw [hr] at this
    cases this
  | some tid =>
    obtain ⟨t, mem, eq, _, repeats⟩ := h.invariant.terminal s hs tid ht
    have le : t.prefixLength ≤ e.prefixLength := by
      apply Nat.le_of_not_lt
      intro lt
      have := (repeats e he).1 lt
      rw [hr] at this
      cases this
    have rej := ((repeats e he).2 le).symm.trans hr
    have found : (st.evaluations s.id).find? (fun x => x.id == tid) = some t := by
      cases hf : (st.evaluations s.id).find? (fun x => x.id == tid) with
      | none => exact absurd (by simp [eq]) (List.find?_eq_none.mp hf t mem)
      | some x =>
        have xid : x.id = tid := by simpa using List.find?_some hf
        rw [← h.invariant.evaluation_of_mem (List.mem_of_find?_eq_some hf),
          ← h.invariant.evaluation_of_mem mem, xid, eq]
    simp [issueReceipt, ha, ht, found, guard, rej]

variable {m : Type → Type} {ε : Type} {B : Storage m ε} [Monad m] [Runtime m]
  {p q : ProtocolState O B} {move : Move O} {status : Status} {ev : Option Evaluation}

/-- Any status receipt, whether submitted or inspected, verifies at the requested study's
literal key in the backend. -/
theorem ProtocolStep.receipt_sound (sound : B.Sound A.host) (h : p.Invariant A)
    (run : ProtocolStep A p move (.status id status ev (some c)) q) :
    RequestsStatus move id ∧ B.key id = id ∧ c.Valid A q.store id := by
  obtain ⟨inv, _, _, origin, s, hs, _, _, hc⟩ := run.sound sound h
  obtain ⟨mem, rfl⟩ := Store.study_eq_some hs
  exact ⟨origin, sound.keyFixed _ _ inv.invariant mem, inv.receipt hs hc.symm⟩

/-- A returned receipt supplies the membership witness of Savi.traceRejections at the
requested identity. The existential is definitionally its membership predicate. -/
theorem ProtocolStep.receipt_traceRejections {Ω : Type _} {tr : Nat → Ω → Store}
    {t : Nat} {ω : Ω} (sound : B.Sound A.host) (h : p.Invariant A)
    (run : ProtocolStep A p move (.status id status ev (some c)) q) (atTime : tr t ω = q.store) :
    ∃ n s e, (tr n ω).study id = some s ∧ e ∈ (tr n ω).evaluations id ∧
      e.decision = .rejectNull := by
  obtain ⟨_, _, _, s, e, hs, he, _, _, _, hr, _⟩ := run.receipt_sound sound h
  exact ⟨t, s, e, by rw [atTime]; exact hs, by rw [atTime]; exact he, hr⟩

end Savi.Protocol
