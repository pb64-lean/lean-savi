import Savi.Service.Encoding
import Savi.Runtime.InMemory

/-!
# The dispatch

A request value to the runtime call it names, through any `Runtime`, and
its response value. The wire boundary checks are made here, before the
runtime is called: `Register` refuses a predictable stake policy, because
the wire encoding cannot carry a stake rule, and limits the cost of a
constant grid; `Score` refuses a value digest other than the study's. Every
other refusal is the runtime's and is raised in the runtime's monad, where
the host translates it.
-/

namespace Savi.Service

/-- The largest constant-grid exponent admitted by the service. Its dyadic
denominator occupies at most `1025` bits. This is a wire admission bound,
not a restriction on the specification or the in-process runtime. -/
def maxStakeGridExponent : Nat := 1024

/-- The aggregate constant-grid cost admitted by the service, charging
`e + 1` per exponent. This bounds both the sum of the denominators' bit
lengths and the component count, including a grid of zero exponents. -/
def maxStakeGridCost : Nat := 4096

/-- Checks the grid against the remaining cost without materializing a
denominator, stopping at the first excess. -/
private def stakeGridFits : Nat → List Nat → Bool
  | _, [] => true
  | remaining, e :: es =>
    if e > maxStakeGridExponent then false
    else if e ≥ remaining then false
    else stakeGridFits (remaining - (e + 1)) es

/-- Whether a constant grid meets the service's exponent and aggregate
cost bounds. The traversal inspects at most `maxStakeGridCost + 1`
components and never exponentiates. Nonemptiness remains the runtime's
specification check. -/
def stakeGridAdmissible (exponents : List Nat) : Bool :=
  stakeGridFits maxStakeGridCost exponents

/-- The dispatch: a request value to the runtime call it names, through any
`Runtime m`, and its response value. `Register` refuses a predictable stake
policy before calling the runtime, because the wire encoding cannot carry a
stake rule, a function of the accepted prefix; a predictable policy is bound
in-process at registration. A constant grid must meet `stakeGridAdmissible`
before the runtime materializes its dyadic stakes. `Score` reads the study
and refuses a value digest other than the study's `scoreDigest` before
calling the runtime, so that a foreign digest is refused before any refusal
of the unit. Every other refusal is the runtime's and is raised in `m`. -/
def call {m : Type → Type} [Monad m] [Runtime m] : Request → m Response
  | .register r =>
    match r.specification.stakes with
    | .predictable _ _ => pure (.refused Error.predictablePolicy)
    | .constantGrid exponents =>
      if !stakeGridAdmissible exponents then pure (.refused Error.stakeGridTooLarge)
      else do
        let id ← Runtime.register r.specification
        pure (.register ⟨id⟩)
  | .enroll r => do
    let e ← Runtime.enroll r.study r.unit r.data
    pure (.enroll ⟨e⟩)
  | .score r => do
    let view ← Runtime.read r.study
    if view.study.scoreDigest ≠ r.valueDigest then
      pure (.refused (Error.ofRuntime .scoreDigestMismatch))
    else
      Runtime.score r.study r.unit r.arm r.value
      pure (.score ⟨⟩)
  | .admit r => do
    let rule ← Runtime.admit r.study r.unit
    pure (.admit ⟨rule⟩)
  | .evaluate r => do
    let e ← Runtime.evaluate r.study r.verdicts
    pure (.evaluate ⟨e⟩)
  | .resume r => do
    let e ← Runtime.resume r.study
    pure (.resume ⟨e⟩)
  | .read r => do
    let v ← Runtime.read r.study
    pure (.read ⟨v⟩)

end Savi.Service
