import Test.AxiomCheck
import experiments.Main
import experiments.OrderIndependence

/-! The two roots cover the server and the proofs. Require every application
module to be present even if its current public theorem inventory is empty. -/

axiom_check "experiments", "experiments.Model", "experiments.Sql", "experiments.Outcomes",
  "experiments.Drain", "experiments.Engine", "experiments.Http", "experiments.Server",
  "experiments.Main", "experiments.Batching", "experiments.Results", "experiments.OrderIndependence"
  theorems [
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
