import Savi.Core.Basic
import Savi.Core.Rat
import Savi.Core.Bet
import Savi.Core.Evidence
import Savi.Core.Decide
import Test.AxiomCheck

/-!
Axiom check of `Savi.Core`: every public theorem of the layer is enumerated here
by name, and the check fails unless each depends on no axiom outside
`propext`, `Classical.choice` and `Quot.sound` and unless every public theorem
of the layer is enumerated.
-/

axiom_check "Savi.Core" theorems [
  Savi.Digest.size,
  Savi.Ticket.lt,
  Savi.Ticket.value_lt_space,
  Savi.Decision.isTerminal_iff,
  Savi.Rational.inv_nonneg,
  Savi.Rational.div_nonneg,
  Savi.Rational.le_div_iff,
  Savi.Rational.div_le_iff,
  Savi.Rational.div_le_div_of_le_left,
  Savi.Rational.abs_div_le,
  Savi.Rational.sum_map_one,
  Savi.neg_le_clip,
  Savi.clip_le,
  Savi.clip_abs_le,
  Savi.clip_eq_of_abs_le,
  Savi.betFactor_nonneg,
  Savi.ipwScore_abs_le,
  Savi.efactor_scored_nonneg,
  Savi.efactor_paired_nonneg,
  Savi.efactor_assigned_nonneg,
  Savi.efactor_nonneg,
  Savi.efactor_assigned_eq,
  Savi.betFactor_ipwScore_counterexample,
  Savi.componentWealth_nil,
  Savi.componentWealth_append,
  Savi.componentWealth_nonneg,
  Savi.evidence_nil,
  Savi.evidence_append,
  Savi.evidence_nonneg,
  Savi.componentWealthWith_nil,
  Savi.componentWealthWith_append,
  Savi.componentWealthWith_const,
  Savi.componentWealthWith_nonneg,
  Savi.evidenceWith_nil,
  Savi.evidenceWith_const,
  Savi.evidenceWith_append,
  Savi.evidenceWith_nonneg,
  Savi.decide_rejectNull_iff,
  Savi.rejectNull_implies_verdicts,
  Savi.rejectNull_implies_window,
  Savi.decide_exhausted_iff,
  Savi.decide_continue_iff,
  Savi.decide_vetoed_iff
]

def main : IO UInt32 := do
  IO.println "PASS: axiom check of Savi.Core"
  return 0
