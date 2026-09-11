import Savi.Service.Encoding
import Savi.Runtime.InMemory

/-!
# The dispatch

A request value to the runtime call it names, through any `Runtime`, and
its response value. The two checks the wire boundary adds are made here,
before the runtime is called: `Register` refuses a predictable stake policy,
because the wire encoding cannot carry a stake rule, and `Score` refuses a
value digest other than the study's. Every other refusal is the runtime's
and is raised in the runtime's monad, where the host translates it.
-/

namespace Savi.Service

/-- The dispatch: a request value to the runtime call it names, through any
`Runtime m`, and its response value. `Register` refuses a predictable stake
policy before calling the runtime, because the wire encoding cannot carry a
stake rule, a function of the accepted prefix; a predictable policy is bound
in-process at registration. `Score` reads the study and refuses a value
digest other than the study's `scoreDigest` before calling the runtime, so
that a foreign digest is refused before any refusal of the unit. Every other
refusal is the runtime's and is raised in `m`. -/
def call {m : Type → Type} [Monad m] [Runtime m] : Request → m Response
  | .register r =>
    match r.specification.stakes with
    | .predictable _ _ => pure (.refused Error.predictablePolicy)
    | .constantGrid _ => do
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
