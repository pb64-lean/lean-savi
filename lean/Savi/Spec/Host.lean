import Savi.Core.Bet

/-!
# What the host supplies

Data known at enrollment, the host's valuation of outcomes with its
exclusion rules by scope, the paired score, the host's predictable stake
policy as a stake rule, and the host's entropy.
-/

namespace Savi

/-- Data known at enrollment, before any outcome exists: the host's
attributes of the unit, as name and value pairs. -/
structure EnrollmentData where
  /-- The attributes, as name and value pairs. -/
  attributes : List (String × String)
deriving DecidableEq, Repr

/-- The host's valuation of outcomes. `Outcome` is opaque to the runtime. -/
structure Valuation (Outcome : Type) where
  /-- The identity of the host's score or e-factor function. -/
  digest : Digest
  /-- For `scored`, `paired` and `assigned`: a rational score of one outcome.
  For `direct`: a nonnegative e-factor. -/
  value : Outcome → Rat
  /-- Exclusion from data known at enrollment: the name of the rule that
  excludes the unit, if one does. -/
  excludeAtEnrollment : EnrollmentData → Option String
  /-- Exclusion by the baseline arm (paired design): the name of the rule
  that excludes the unit, if one does, read from the stored score of the
  baseline arm's outcome, since outcomes never cross the runtime boundary;
  the rule reads nothing the clipped score does not carry. The candidate
  outcome is not an argument of either function, so the declared scope is
  enforced by the type. -/
  excludeByBaseline : Rat → Option String

/-- The raw paired score is `v.value candidate - v.value baseline`. Positive
favours the candidate. -/
def pairedScore {Outcome : Type} (v : Valuation Outcome) (baseline candidate : Outcome) : Rat :=
  v.value candidate - v.value baseline

/-- The candidate score minus the baseline score after clipping each arm to
the study's bound. The runtime constructs its paired input from these stored
arm scores. -/
def clippedPairedScore {Outcome : Type} (bound : Rat) (v : Valuation Outcome)
    (baseline candidate : Outcome) : Rat :=
  clip bound (v.value candidate) - clip bound (v.value baseline)

/-- The host's predictable stake policy, supplied in-process at registration
and bound to a study whose stake policy is `StakePolicy.predictable name
digest` with this rule's digest: one stake rule per component, each a
function of the accepted prefix before a step to the fraction of wealth bet
on the unit admitted at that step. Evaluation applies the rules through
`evidenceWith`. The binding is the runtime's: registration refuses a
predictable policy whose digest is not the supplied rule's, as it binds the
valuation by its digest. -/
structure StakeRule where
  /-- The identity of the rule, named by the study's stake policy. -/
  digest : Digest
  /-- The stake rule of each component: the stake of a step as a function of
  the accepted prefix before it. -/
  components : List (List Input → Stake)

/-- The host's entropy. Tickets are integers in `[0, 2^53)`, drawn and
stored at enrollment. -/
class TicketSource (m : Type → Type) where
  /-- Draws one ticket. -/
  draw : m Ticket

end Savi
