import experiments.Model
import Savi.Runtime.Invariant

/-! Statistical observations of an experiment depend on the accepted input stream
and the prefixes evaluated. Evaluation UUIDs identify persisted rows. -/

namespace Experiments

open Savi

/-- The stopping prefix and decision exposed by the stored terminal evaluation. -/
def stoppingResult (st : Store) (s : Study) : Option (Nat × Decision) :=
  (s.terminalEvaluation.bind st.evaluation).map fun e => (e.prefixLength, e.decision)

private def atPrefix (spec : StudySpec) (pre : List Input) (n : Nat) : Decision :=
  spec.decide n (evidenceOf (spec.evaluateGrid (pre.take n))) []

private def FirstStop (lengths : List Nat) (decision : Nat → Decision) :
    Option (Nat × Decision) → Prop
  | none => ∀ n ∈ lengths, decision n = .continue
  | some (n, d) => n ∈ lengths ∧ decision n = d ∧ d ≠ .continue ∧
      ∀ k ∈ lengths, k < n → decision k = .continue

private theorem firstStop_unique {ns : List Nat} {f : Nat → Decision}
    {a b : Option (Nat × Decision)} (ha : FirstStop ns f a) (hb : FirstStop ns f b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact False.elim (hb.2.2.1 (hb.2.1 ▸ ha b.1 hb.1))
  | some a =>
    cases b with
    | none => exact False.elim (ha.2.2.1 (ha.2.1 ▸ hb a.1 ha.1))
    | some b =>
      have hn : a.1 = b.1 := by
        apply Nat.le_antisymm <;> apply Nat.le_of_not_lt
        · intro h; exact hb.2.2.1 (hb.2.1 ▸ ha.2.2.2 _ hb.1 h)
        · intro h; exact ha.2.2.1 (ha.2.1 ▸ hb.2.2.2 _ ha.1 h)
      exact congrArg some (Prod.ext hn (ha.2.1.symm.trans ((congrArg f hn).trans hb.2.1)))

private theorem lookup_evaluation {st : Store} (inv : st.Invariant)
    {id : StudyId} {e : Evaluation} (he : e ∈ st.evaluations id) :
    st.evaluation e.id = some e := by
  have row := (Store.mem_rowsOf _ _ _).mp he
  cases h : st.evaluation e.id with
  | none => exact False.elim ((Store.evaluation_eq_none.mp h) id e row rfl)
  | some other =>
    obtain ⟨sid, hm, hi⟩ := Store.evaluation_eq_some h
    rw [(inv.evaluationIdsDistinct _ _ _ _ hm row hi).2]

private theorem stored_decision_rule {st : Store} (inv : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {grid : List Nat} (hg : s.specification.stakes = .constantGrid grid)
    (hc : s.specification.conditions = []) {e : Evaluation} (he : e ∈ st.evaluations s.id) :
    s.specification.decide e.prefixLength e.evidence e.verdicts =
      atPrefix s.specification (inputs st s) e.prefixLength := by
  have hv := inv.evaluationsVerdicts s hs e he
  have hnil : e.verdicts = [] := by
    rw [hc] at hv
    cases hvd : e.verdicts with
    | nil => rfl
    | cons v vs => simp [verdictsMatch, hvd] at hv
  rw [hnil, inv.evaluationsEvidence _ e he, inv.evaluationsComponents s hs grid hg e he]
  rfl

private theorem firstStop_store {st : Store} (inv : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {grid : List Nat} (hg : s.specification.stakes = .constantGrid grid)
    (hc : s.specification.conditions = []) :
    FirstStop ((st.evaluations s.id).map Evaluation.prefixLength)
      (atPrefix s.specification (inputs st s)) (stoppingResult st s) := by
  have decided := inv.evaluationsDecided s hs
  unfold stoppingResult
  cases ht : s.terminalEvaluation with
  | none =>
    rw [ht] at decided
    intro n hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
    exact (stored_decision_rule inv hs hg hc he).symm.trans
      ((decided e he).symm.trans (inv.active s hs ht e he))
  | some tid =>
    rw [ht] at decided
    obtain ⟨t, tm, ti, noncont, through⟩ := decided
    obtain ⟨t', tm', ti', _, history⟩ := inv.terminal s hs tid ht
    have eq := (inv.evaluationIdsDistinct _ _ _ _ ((Store.mem_rowsOf _ _ _).mp tm')
      ((Store.mem_rowsOf _ _ _).mp tm) (ti'.trans ti.symm)).2
    subst t'
    simp only [Option.bind_some, ← ti, lookup_evaluation inv tm, Option.map_some, FirstStop]
    refine ⟨List.mem_map.mpr ⟨t, tm, rfl⟩, ?_, noncont, ?_⟩
    · exact (stored_decision_rule inv hs hg hc tm).symm.trans ((through t tm (Nat.le_refl _)).symm)
    · intro k hk hlt
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      exact (stored_decision_rule inv hs hg hc he).symm.trans
        ((through e he (Nat.le_of_lt hlt)).symm.trans ((history e he).1 hlt))

private theorem resume_observation {st : Store} (inv : st.Invariant) {s : Study}
    (hs : s ∈ st.studies) {grid : List Nat} (hg : s.specification.stakes = .constantGrid grid)
    {uid : EvaluationId} {e : Evaluation} (run : st.resume host s.id uid = .ok e) :
    e.evidence = evidenceOf (s.specification.evaluateGrid (inputs st s)) ∧
    e.decision = ((stoppingResult st s).map Prod.snd).getD .continue := by
  have comp := resume_components_eq inv hs hg run
  change e.components = s.specification.evaluateGrid (inputs st s) at comp
  rw [← comp]
  unfold Store.resume at run
  rw [inv.study_of_mem hs] at run
  dsimp only at run
  split at run
  · contradiction
  · split at run
    · rename_i l hl
      split at run
      · rename_i matched
        cases run
        have hm := Store.latestEvaluation_mem hl
        refine ⟨inv.evaluationsEvidence _ _ hm, ?_⟩
        unfold stoppingResult
        cases ht : s.terminalEvaluation with
        | none => exact inv.active s hs ht _ hm
        | some tid =>
          obtain ⟨t, tm, ti, _, history⟩ := inv.terminal s hs tid ht
          simp only [Option.bind_some, ← ti, lookup_evaluation inv tm, Option.map_some, Option.getD_some]
          exact (history _ hm).2 (matched.1 ▸ (inv.evaluationsPrefix s hs t tm).1)
      · split at run <;> cases run
        refine ⟨rfl, ?_⟩
        unfold stoppingResult
        cases s.terminalEvaluation.bind st.evaluation <;> rfl
    · split at run <;> cases run
      refine ⟨rfl, ?_⟩
      unfold stoppingResult
      cases s.terminalEvaluation.bind st.evaluation <;> rfl

/-- Two invariant experiment stores with the same accepted inputs and evaluation
lengths give the same exact evidence, current decision and first stopping prefix,
even when all evaluation identifiers differ. -/
theorem results_eq_of_evaluated_prefixes {a b : Store} (ia : a.Invariant) (ib : b.Invariant)
    {s t : Study} (hs : s ∈ a.studies) (ht : t ∈ b.studies)
    (spec : s.specification = t.specification) {grid : List Nat}
    (hg : s.specification.stakes = .constantGrid grid) (hc : s.specification.conditions = [])
    (pre : inputs a s = inputs b t)
    (lengths : (a.evaluations s.id).map Evaluation.prefixLength =
      (b.evaluations t.id).map Evaluation.prefixLength)
    {u v : EvaluationId} {x y : Evaluation}
    (rx : a.resume host s.id u = .ok x) (ry : b.resume host t.id v = .ok y) :
    x.evidence = y.evidence ∧ x.decision = y.decision ∧ stoppingResult a s = stoppingResult b t := by
  have la := firstStop_store ia hs hg hc
  rw [lengths, spec, pre] at la
  have stop := firstStop_unique la (firstStop_store ib ht (spec ▸ hg) (spec ▸ hc))
  obtain ⟨vx, dx⟩ := resume_observation ia hs hg rx
  obtain ⟨vy, dy⟩ := resume_observation ib ht (spec ▸ hg) ry
  exact ⟨by rw [vx, vy, pre, spec], by rw [dx, dy, stop], stop⟩

end Experiments
