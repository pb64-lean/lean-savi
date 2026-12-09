import experiments.Batching
import experiments.Results

/-! Comparison of complete finalized-outcome histories at the experiment API. -/

namespace Experiments

open Savi

private theorem resultStudy {initial final : Store} {id : StudyId} {s : Study}
    (registered : initial.study id = some s)
    (preserved : (final.study id).map Study.specification =
      (initial.study id).map Study.specification) :
    ∃ t, final.study id = some t ∧ t.specification = s.specification := by
  rw [registered] at preserved
  cases h : final.study id with
  | none => simp [h] at preserved
  | some t => exact ⟨t, rfl, by simpa [h] using preserved⟩

/-- Over a fixed enrollment history, two successful sequences of batches delivering
the same units' consistent final outcomes give identical positioned admissions,
component wealths, exact evidence, decision and stopping prefix. Batch boundaries,
arrival order, duplicate counts and generated evaluation identities can all differ.
The initial state is invariant and drained; it may already include scores behind a gap. -/
theorem outcome_order_independent {c : Catalog} {values : UnitId → Rat}
    {initial a b : Store} {left right : List (List Event)} {s : Study}
    (inv : initial.Invariant) (noExclusions : initial.exclusions c.id = [])
    (drained : drainPlan c.id initial = []) (registered : initial.study c.id = some s)
    {grid : List Nat} (policy : s.specification.stakes = .constantGrid grid)
    (conditions : s.specification.conditions = [])
    (runA : BatchRun c values initial left a) (runB : BatchRun c values initial right b)
    (delivered : ∀ u, u ∈ left.flatten.map Event.unit ↔ u ∈ right.flatten.map Event.unit)
    {uid vid : EvaluationId} {x y : Evaluation}
    (readA : a.resume host c.id uid = .ok x) (readB : b.resume host c.id vid = .ok y) :
    a.admissions c.id = b.admissions c.id ∧ x.components = y.components ∧
    x.evidence = y.evidence ∧ x.decision = y.decision ∧
    (a.study c.id).bind (stoppingResult a) = (b.study c.id).bind (stoppingResult b) := by
  obtain ⟨ia, rosterA, _, specA, scoreA, admA, lenA⟩ := batchRun_effect inv noExclusions drained runA
  obtain ⟨ib, rosterB, _, specB, scoreB, admB, lenB⟩ := batchRun_effect inv noExclusions drained runB
  have scores : ∀ u, a.scores c.id u = b.scores c.id u := by
    intro u
    rw [scoreA, scoreB]
    simp only [delivered]
  have completed : completedPrefix c.id initial a = completedPrefix c.id initial b := by
    simp only [completedPrefix, scores]
  have admissions : a.admissions c.id = b.admissions c.id := by rw [admA, admB, completed]
  have lengths : (a.evaluations c.id).map Evaluation.prefixLength =
      (b.evaluations c.id).map Evaluation.prefixLength := by rw [lenA, lenB, completed]
  obtain ⟨sa, ha, spec_a⟩ := resultStudy registered specA
  obtain ⟨sb, hb, spec_b⟩ := resultStudy registered specB
  obtain ⟨hma, ida⟩ := Store.study_eq_some ha
  obtain ⟨hmb, idb⟩ := Store.study_eq_some hb
  have studySpec := spec_a.trans spec_b.symm
  have pre : inputs a sa = inputs b sb := by
    simp only [inputs, ida, idb, admissions, Store.enrollment, Store.enrollments,
      rosterA, rosterB, scores, studySpec]
  have ga : sa.specification.stakes = .constantGrid grid := spec_a.symm ▸ policy
  have gb : sb.specification.stakes = .constantGrid grid := spec_b.symm ▸ policy
  have ra : a.resume host sa.id uid = .ok x := ida ▸ readA
  have rb : b.resume host sb.id vid = .ok y := idb ▸ readB
  have comps := resume_components_eq ia hma ga ra
  have comps' := resume_components_eq ib hmb gb rb
  obtain ⟨ev, dec, stop⟩ := results_eq_of_evaluated_prefixes ia ib hma hmb studySpec
    ga (spec_a.symm ▸ conditions) pre (by simpa only [ida, idb] using lengths) ra rb
  exact ⟨admissions, by rw [comps, comps', pre, studySpec], ev, dec, by simpa only [ha, hb, Option.bind_some] using stop⟩

end Experiments
