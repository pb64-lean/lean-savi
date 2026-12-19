import Savi.Protocol.Steps

/-! Arbitrary interleavings of deliveries and settlement on a fixed roster. -/

namespace Savi.Protocol

variable {O : Type} {A : Authority O} {m : Type → Type} {ε : Type} {B : Storage m ε}
  {p q a b : ProtocolState O B} {id : StudyId} {s : Study} {f : Realization O}

private theorem fixed_trans {x y z : Store} (h : Fixed x y) (g : Fixed y z) : Fixed x z :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.trans h.2.2.2⟩

private theorem fixed_study {x y : Store} (h : Fixed x y) (hs : x.study id = some s) :
    y.study id = some s := by simpa only [Store.study, h.1] using hs

private theorem fixed_roster {x y : Store} (h : Fixed x y) (i : StudyId) :
    committedEnrollments y i = committedEnrollments x i := by
  simp only [committedEnrollments, Store.enrollments, Store.excluded, Store.exclusions,
    h.2.1, h.2.2.1]

private theorem finalize_log {j : Journal O} {d : OutcomeDelivery O}
    (hc : Consistent j id f) (ok : f d.unit d.arm = d.outcome)
    (u : UnitId) (k : Option Arm) (o : O) :
    (j.finalize id d).deliveredOutcomes id u k = some o ↔
      j.deliveredOutcomes id u k = some o ∨ (⟨u, k, o⟩ : OutcomeDelivery O) = d := by
  cases d with
  | mk v a x =>
    change f v a = x at ok
    simp only [Journal.finalize]
    split
    · rename_i old
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp old
      have eq := (hc _ _ _ hy).symm.trans ok
      subst y
      exact ⟨Or.inl, fun h => h.elim (fun z => z) (fun z => by cases z; exact hy)⟩
    · rename_i fresh
      rw [Journal.delivered_record _ _ _ (Option.not_isSome_iff_eq_none.mp fresh)]
      simp only [true_and, OutcomeDelivery.mk.injEq]
      split
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := eq
        cases h : j.deliveredOutcomes id u k with
        | none => simp [eq_comm]
        | some y => simp [h] at fresh
      · rename_i diff
        exact ⟨Or.inl, fun h => h.resolve_right (fun eq => diff ⟨eq.1, eq.2.1⟩)⟩

private theorem available_eq {x y : Store} {j k : Journal O} {e : Enrollment}
    (l : Linked A x j s e) (r : Linked A y k s e)
    (same : ∀ u a, j.deliveredOutcomes s.id u a = k.deliveredOutcomes s.id u a) :
    available x s e = available y s e := by
  have eq : ∀ a, s.specification.design = .paired ∨ a = none →
      slot (x.scores s.id e.unit) a = slot (y.scores s.id e.unit) a := by
    intro a ha
    rw [l a ha, r a ha, same]
  have one := eq none (.inr rfl)
  unfold slot at one
  cases hd : s.specification.design with
  | paired =>
    have left := eq (some .baseline) (.inl hd)
    have right := eq (some .candidate) (.inl hd)
    unfold slot at left right
    simp only [available, hd, inputOf, baselineScore?, candidateScore?, left, right]
  | _ => simp only [available, hd, inputOf, singleScore?, one]

private theorem take_congr {es : List Enrollment} {l r : Enrollment → Bool}
    (h : ∀ e ∈ es, l e = r e) : es.takeWhile l = es.takeWhile r := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.takeWhile_cons, List.takeWhile_cons, h e List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem e hx))]

private theorem same_rows {x y : Store} {j k : Journal O} (hx : Facts A x j) (hy : Facts A y k)
    (units : (x.admissions id).map Admission.unit = (y.admissions id).map Admission.unit) :
    x.admissions id = y.admissions id := by
  have len := congrArg List.length units
  simp only [List.length_map] at len
  have pos := hx.invariant.admissionsDense id
  rw [(hx.ordered id).1, len, ← hy.invariant.admissionsDense, (hy.ordered id).1] at pos
  apply List.ext_getElem len
  intro i hi hj
  have eq₁ := congrArg (·[i]?) pos
  have eq₂ := congrArg (·[i]?) units
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at eq₁ eq₂
  generalize (x.admissions id)[i] = u, (y.admissions id)[i] = v at *
  cases u
  cases v
  simp only at eq₁ eq₂
  rw [eq₁, eq₂]

variable [Monad m] [Runtime m]

/-- A delivery history ends in settlement. Intermediate settlements mark arbitrary batch
boundaries, including empty batches. Every event is an actual successful protocol step. -/
inductive DeliveryRun (A : Authority O) (id : StudyId) :
    ProtocolState O B → List (OutcomeDelivery O) → ProtocolState O B → Prop
  | finish {p q r} (run : ProtocolStep A p (.trusted (.settlePrefix id)) r q) :
      DeliveryRun A id p [] q
  | batch {p q z r ds} (run : ProtocolStep A p (.trusted (.settlePrefix id)) r q)
      (rest : DeliveryRun A id q ds z) : DeliveryRun A id p ds z
  | deliver {p q z r ds} (d : OutcomeDelivery O)
      (run : ProtocolStep A p (.trusted (.finalizeOutcome id d.unit d.arm d.outcome)) r q)
      (rest : DeliveryRun A id q ds z) : DeliveryRun A id p (d :: ds) z

private theorem run_effect (sound : B.Sound A.host) {ds : List (OutcomeDelivery O)}
    (run : DeliveryRun A id p ds q) (h : p.Invariant A) (hs : p.store.study id = some s)
    (hc : Consistent p.journal id f) (ok : ∀ d ∈ ds, f d.unit d.arm = d.outcome) :
    q.Invariant A ∧ Fixed p.store q.store ∧ Settled q.store s ∧ Consistent q.journal id f ∧
    ∀ u k o, q.journal.deliveredOutcomes id u k = some o ↔
      p.journal.deliveredOutcomes id u k = some o ∨ ⟨u, k, o⟩ ∈ ds := by
  induction run with
  | finish run =>
    obtain ⟨inv, fixed, eq, settled, _⟩ := settle_effect sound h hs run
    exact ⟨inv, fixed, settled, eq.symm ▸ hc, by simp [eq]⟩
  | batch run _ ih =>
    obtain ⟨inv, fixed, eq, _, _⟩ := settle_effect sound h hs run
    obtain ⟨hz, fix, settled, cons, log⟩ :=
      ih inv (fixed_study fixed hs) (by rw [eq]; exact hc) ok
    exact ⟨hz, fixed_trans fixed fix, settled, cons, by rw [eq] at log; exact log⟩
  | @deliver p q z r ds d run _ ih =>
    obtain ⟨inv, fixed, eq, _⟩ := finalize_effect sound h d run
    have add := finalize_log hc (ok d List.mem_cons_self)
    have next : Consistent (p.journal.finalize id d) id f := by
      intro u k o ho
      rcases (add u k o).mp ho with old | new
      · exact hc _ _ _ old
      · cases new
        exact ok _ List.mem_cons_self
    obtain ⟨hz, fix, settled, cons, log⟩ :=
      ih inv (fixed_study fixed hs) (by rw [eq]; exact next)
        (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    refine ⟨hz, fixed_trans fixed fix, settled, cons, ?_⟩
    intro u k o
    rw [log, eq, add, List.mem_cons, or_assoc]

/-- The decision Runtime would record for fixed verdicts at this prefix, respecting
the original terminal evaluation if there is one. -/
def decisionAt (st : Store) (s : Study) (rules : List (List Input → Rat)) (vs : List Verdict) :
    Decision :=
  st.decisionOf s (inputs st s).length (evidenceOf (prefixWealth st s rules).2) vs

/-- Two successful histories with the same consistent deliveries, in any order and with
any duplicate counts or batching, have identical positioned admissions, inputs, component
wealths, evidence and fixed-verdict decisions. Even an initial gap is allowed. -/
theorem delivery_order_independent (sound : B.Sound A.host) (h : p.Invariant A)
    (hs : p.store.study s.id = some s) {left right : List (OutcomeDelivery O)}
    (runA : DeliveryRun A s.id p left a) (runB : DeliveryRun A s.id p right b)
    (same : ∀ d, d ∈ left ↔ d ∈ right) (hc : Consistent p.journal s.id f)
    (ok : ∀ d ∈ left, f d.unit d.arm = d.outcome)
    (rules : List (List Input → Rat)) (vs : List Verdict) :
    a.store.admissions s.id = b.store.admissions s.id ∧
    inputs a.store s = inputs b.store s ∧
    (prefixWealth a.store s rules).2 = (prefixWealth b.store s rules).2 ∧
    evidenceOf (prefixWealth a.store s rules).2 = evidenceOf (prefixWealth b.store s rules).2 ∧
    decisionAt a.store s rules vs = decisionAt b.store s rules vs := by
  obtain ⟨ia, fa, sa, ca, la⟩ := run_effect sound runA h hs hc ok
  obtain ⟨ib, fb, sb, cb, lb⟩ :=
    run_effect sound runB h hs hc (fun d hd => ok d ((same d).mpr hd))
  have log : ∀ u k, a.journal.deliveredOutcomes s.id u k =
      b.journal.deliveredOutcomes s.id u k := by
    intro u k
    exact Option.ext fun o => by rw [la, lb, same]
  have ma := (Store.study_eq_some (fixed_study fa hs)).1
  have mb := (Store.study_eq_some (fixed_study fb hs)).1
  have roster := (fixed_roster fa s.id).trans (fixed_roster fb s.id).symm
  have rows : a.store.admissions s.id = b.store.admissions s.id := by
    apply same_rows ia ib
    rw [sa, sb, roster]
    apply congrArg (List.map Enrollment.unit)
    apply take_congr
    intro e he
    have ea := (List.mem_filter.mp (roster.symm ▸ he : e ∈ committedEnrollments a.store s.id)).1
    have eb := (List.mem_filter.mp he).1
    rw [available_eq (ia.linked s ma e ea) (ib.linked s mb e eb) log]
  have pre : inputs a.store s = inputs b.store s := by
    rw [ia.inputs_prefix ma ca, ib.inputs_prefix mb cb, roster, rows]
  have comp : (prefixWealth a.store s rules).2 = (prefixWealth b.store s rules).2 := by
    simp only [prefixWealth, pre, Store.latestEvaluation, Store.evaluations, fa.2.2.2, fb.2.2.2]
  exact ⟨rows, pre, comp, congrArg evidenceOf comp, by
    have ev : a.store.evaluation = b.store.evaluation := by
      funext i
      simp only [Store.evaluation, fa.2.2.2, fb.2.2.2]
    simp only [decisionAt, pre, comp, Store.decisionOf, ev]⟩

/-- A successful evaluation under the resolved host rules has exactly the components,
evidence and decision compared in delivery_order_independent. -/
theorem evaluate_decisionAt {st after : Store} {vs : List Verdict} {eid : EvaluationId}
    {ev : Evaluation} {rules : List (List Input → Rat)} (hs : st.study s.id = some s)
    (hr : A.host.rules? s.specification = some rules)
    (op : st.evaluate A.host s.id vs eid = .ok (ev, after)) :
    ev.components = (prefixWealth st s rules).2 ∧
    ev.evidence = evidenceOf (prefixWealth st s rules).2 ∧ ev.decision = decisionAt st s rules vs := by
  unfold Store.evaluate at op
  simp only [hs, hr] at op
  repeat' split at op
  all_goals cases op <;> simp only [Host.wealthFrom_eq hr, decisionAt, prefixWealth, and_self]

end Savi.Protocol
