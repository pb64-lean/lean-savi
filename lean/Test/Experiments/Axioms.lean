import Test.AxiomCheck
import experiments.OrderIndependence

/-! Exact public theorem and axiom inventory for the experiment application. -/

axiom_check "experiments" theorems [
  Experiments.recordEvents_invariant,
  Experiments.recordEvents_spec,
  Experiments.recordEvents_order_independent,
  Experiments.recordEvents_valid,
  Experiments.drainPlan_longestPrefix,
  Experiments.drainPlan_ordered,
  Experiments.runDrainPlan_effect,
  Experiments.results_eq_of_evaluated_prefixes,
  Experiments.batchRun_effect,
  Experiments.outcome_order_independent,
  -- Generated course-of-values eliminator registered as a theorem by Lean.
  Experiments.BatchRun.brecOn]

def main : IO UInt32 := do
  IO.println "PASS: axiom check of the experiment application"
  return 0
