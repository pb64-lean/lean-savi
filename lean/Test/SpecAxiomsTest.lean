import Savi.Spec.Study
import Savi.Spec.Evaluate
import Savi.Spec.Host
import Savi.Spec.Assign
import Test.AxiomCheck

/-!
Axiom check of `Savi.Spec`: every public theorem of the layer is enumerated here
by name, and the check fails unless each depends on no axiom outside
`propext`, `Classical.choice` and `Quot.sound` and unless every public theorem
of the layer is enumerated.
-/

axiom_check "Savi.Spec" theorems [
  Savi.StudySpec.Valid.alpha,
  Savi.StudySpec.Valid.bound,
  Savi.StudySpec.Valid.window,
  Savi.StudySpec.Valid.allocation,
  Savi.StudySpec.Valid.floor,
  Savi.StudySpec.Valid.names,
  Savi.StudySpec.Valid.fixed,
  Savi.StudySpec.Valid.selection,
  Savi.StudySpec.Valid.stakes,
  Savi.StudySpec.Valid.assignedSelection,
  Savi.StakePolicy.mem_components,
  Savi.StudySpec.components_ne_nil,
  Savi.Validation.ensure_ok_iff,
  Savi.Validation.bind_ok_iff,
  Savi.validate_ok_iff_valid,
  Savi.StudySpec.componentWealth_append,
  Savi.StudySpec.evidence_append,
  Savi.StudySpec.componentWealthWith_append,
  Savi.StudySpec.evidenceWith_const,
  Savi.StudySpec.evidenceWith_append,
  Savi.StudySpec.rejectNull_implies_verdicts,
  Savi.StudySpec.rejectNull_implies_window,
  Savi.StudySpec.decide_exhausted_iff,
  Savi.StudySpec.efactor_nonneg,
  Savi.selection_deterministic,
  Savi.armOf_candidate_iff,
  Savi.armOf_baseline_iff,
  Savi.armOf_ticket_bound,
  Savi.armOf_of_nonpos,
  Savi.armOf_of_one_le,
  Savi.Ticket.length_below,
  Savi.Counting.countP_range_lt,
  Savi.Ticket.countP_below,
  Savi.armOf_candidate_count,
  Savi.clampIndex_pos,
  Savi.clampIndex_lt,
  Savi.clampIndex_eq,
  Savi.clampIndex_intCast,
  Savi.propensity_grid,
  Savi.propensity_pos_lt_one,
  Savi.armOf_propensity_iff,
  Savi.allocation_within_floor_of_le_half,
  Savi.allocation_within_floor
]

def main : IO UInt32 := do
  IO.println "PASS: axiom check of Savi.Spec"
  return 0
