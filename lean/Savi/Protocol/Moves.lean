import Savi.Protocol.Prefix

/-! The source and actor interfaces share a single dispatch with the executable runner. -/

namespace Savi.Protocol

/-- Fixed for a whole history, including the valuation and predictable stake rule. -/
structure Authority (Outcome : Type) where
  /-- The source valuation, enrollment exclusions and stake rule. -/
  host : Host Outcome
  /-- Paired admission can never exclude by its finalized baseline. -/
  noBaselineExclusions : ∀ r, host.valuation.excludeByBaseline r = none

/-- Additional registration policy. Runtime still validates the specification and charges it. -/
def CertifiedSpec (spec : StudySpec) : Bool :=
  spec.budgetAccount.isSome && spec.exclusions.all fun rule => rule.scope == .enrollment

/-- One source observation, indexed by arrival at the trusted boundary. -/
structure Offer where
  unit : UnitId
  data : EnrollmentData
deriving DecidableEq, Repr

/-- One authoritative final outcome. Paired outcomes arrive independently by arm. -/
structure OutcomeDelivery (Outcome : Type) where
  unit : UnitId
  arm : Option Arm
  outcome : Outcome

/-- The offer, accepted input count and disclosure boundary at one enrollment. -/
structure AllocationRecord where
  offer : Offer
  sourceIdx : Nat
  allocationPrefix : Nat
  deliveryCount : Nat
deriving DecidableEq, Repr

/-- Registration and allocation history in enrollment order, including excluded units. -/
structure StudyMeta where
  sourceStart : Nat
  paused : Bool := false
  allocations : List AllocationRecord := []
deriving DecidableEq, Repr

/-- Source commitments in the order in which studies register and enroll. -/
inductive Commitment
  | registration (sourceStart : Nat)
  | allocation (record : AllocationRecord)
deriving DecidableEq, Repr

/-- The study index retains exactly its part of the commitment log. -/
def StudyMeta.entries (info : StudyMeta) : List Commitment :=
  .registration info.sourceStart :: info.allocations.map Commitment.allocation

/-- A finalization belongs to one study but discloses the unit across the entire source. -/
structure Delivery (O : Type) extends OutcomeDelivery O where
  study : StudyId

/-- The source observations and the registered studies sharing them. -/
structure Journal (Outcome : Type) where
  offers : List Offer := []
  commitments : List (StudyId × Commitment) := []
  «meta» : StudyId → Option StudyMeta := fun _ => none
  /-- Units whose intake has closed across all studies, in order of first release. -/
  released : List UnitId := []
  deliveries : List (Delivery Outcome) := []

variable {O : Type} {m : Type → Type} {ε : Type}

/-- The next unused source index. -/
def Journal.sourceCursor (j : Journal O) : Nat := j.offers.length

/-- Close intake once for this unit, independently of outcome arrival. -/
def Journal.releaseUnit (j : Journal O) (u : UnitId) : Journal O :=
  if u ∈ j.released then j else { j with released := j.released ++ [u] }

/-- Replace metadata for just one registered study. -/
def Journal.setMeta (j : Journal O) (id : StudyId) (info : StudyMeta) : Journal O :=
  { j with «meta» := fun i => if i = id then some info else j.meta i }

/-- Register at the next unused offer index and initialize the study index. -/
def Journal.register (j : Journal O) (id : StudyId) : Journal O :=
  { j.setMeta id { sourceStart := j.sourceCursor } with
    commitments := j.commitments ++ [(id, .registration j.sourceCursor)] }

/-- The immutable enrollment record at a study and unit. -/
def Journal.allocationOf (j : Journal O) (id : StudyId) (u : UnitId) : Option AllocationRecord :=
  (j.meta id).bind fun info => info.allocations.find? fun a => a.offer.unit == u

/-- Record the actual input length and number of disclosures before drawing the ticket. -/
def Journal.allocate (j : Journal O) (id : StudyId) (info : StudyMeta) (x : Offer)
    (idx n : Nat) : Journal O :=
  let a : AllocationRecord := ⟨x, idx, n, j.deliveries.length⟩
  { j.setMeta id { info with allocations := info.allocations ++ [a] } with
    commitments := j.commitments ++ [(id, .allocation a)] }

/-- First finalization at a study, unit and source arm. -/
def Journal.deliveredOutcomes (j : Journal O) (id : StudyId) (u : UnitId) (a : Option Arm) :
    Option O :=
  (j.deliveries.find? fun d => decide (id = d.study ∧ u = d.unit ∧ a = d.arm)).map (·.outcome)

/-- Append a fresh finalization to the shared disclosure history. -/
def Journal.record (j : Journal O) (id : StudyId) (d : OutcomeDelivery O) : Journal O :=
  { j with deliveries := j.deliveries ++ [⟨d, id⟩] }

/-- A backend state and its trusted journal, advanced together. -/
structure ProtocolState (O : Type) (B : Storage m ε) where
  backend : B.State
  journal : Journal O := {}

variable {B : Storage m ε}

/-- The runtime projection used in traces. -/
def ProtocolState.store (p : ProtocolState O B) : Store := B.view p.backend

/-- Registration, prospective requests and observations are the entire actor interface. -/
inductive ActorMove
  | register (spec : StudySpec)
  | requestEnrollment (id : StudyId) (unit : UnitId) (sourceIdx : Nat) (data : EnrollmentData)
  | pause (id : StudyId)
  | continueStudy (id : StudyId)
  | submitVerdicts (id : StudyId) (verdicts : List Verdict)
  | inspect (id : StudyId)

/-- The source offers units, closes intake before exposure and finalizes outcomes.
Settlement has no choice of unit. -/
inductive TrustedMove (O : Type)
  | offer (unit : UnitId) (data : EnrollmentData)
  | release (unit : UnitId)
  | finalizeOutcome (id : StudyId) (unit : UnitId) (arm : Option Arm) (outcome : O)
  | settlePrefix (id : StudyId)

/-- Role labels are retained in a protocol history. -/
inductive Move (O : Type)
  | actor (action : ActorMove)
  | trusted (action : TrustedMove O)

/-- A reference to the deciding rejection, even when later evaluations repeat it. -/
structure Receipt where
  study : StudyId
  specificationDigest : Digest
  evaluation : EvaluationId
  prefixLength : Nat
  prefixDigest : Digest
  account : AccountId
deriving DecidableEq, Repr

/-- Only a rejecting terminal row of a funded study can issue a receipt. -/
def issueReceipt (s : Study) (rows : List Evaluation) : Option Receipt := do
  let account ← s.specification.budgetAccount
  let tid ← s.terminalEvaluation
  let t ← rows.find? fun e => e.id == tid
  guard (t.decision == .rejectNull)
  pure ⟨s.id, s.specificationDigest, tid, t.prefixLength, t.prefixDigest, account⟩

/-- Actors see their own enrollment and evaluations, never outstanding scores or future tickets. -/
inductive Reply
  | done
  | registered (id : StudyId)
  | enrolled (e : Enrollment)
  | status (id : StudyId) (status : Status) (latest : Option Evaluation) (receipt : Option Receipt)
deriving DecidableEq, Repr

/-- The source arm is checked before translating to Runtime's paired-only score column. -/
def matchingArm (design : Design) (e : Enrollment) (arm : Option Arm) : Bool :=
  match design with
  | .paired => arm.isSome
  | .assigned => arm.isSome && arm == e.arm
  | .scored | .direct => arm.isNone

/-- Only the paired design records an arm in the score relation. -/
def scoreArm (design : Design) (arm : Option Arm) : Option Arm :=
  if design = .paired then arm else none

/-- Delivery requires a committed enrollment and the correct source arm. -/
def accepts (st : Store) (s : Study) (e : Enrollment) (arm : Option Arm) : Bool :=
  e.selected && (st.excluded s.id e.unit).isNone && matchingArm s.specification.design e arm

/-- A move may refuse before effects, update only the journal, run one operation or drain
a fixed list. The continuation receives the operation's actual result and post-store. -/
inductive Plan (O : Type) (m : Type → Type)
  | refused
  | localUpdate (j : Journal O)
  | call {α : Type} (op : m α) (finish : α → Store → Reply × Journal O)
  | drain (id : StudyId) (es : List Enrollment)

/-- A pause flag is set only for a registered study. -/
def pausePlan (st : Store) (j : Journal O) (id : StudyId) (paused : Bool) : Plan O m :=
  match st.study id, j.meta id with
  | some _, some info => .localUpdate (j.setMeta id { info with paused })
  | _, _ => .refused

variable [Monad m] [Runtime m]

/-- Enrollment requires open intake and the exact data offered at the requested index. -/
def actorPlan (st : Store) (j : Journal O) : ActorMove → Plan O m
  | .register spec =>
    if CertifiedSpec spec then
      .call (Runtime.register spec) fun id _ =>
        (.registered id, j.register id)
    else .refused
  | .requestEnrollment id unit idx data =>
    match st.study id, j.meta id with
    | some s, some info =>
      if info.paused = false ∧ info.sourceStart ≤ idx ∧ j.offers[idx]? = some ⟨unit, data⟩ ∧
          (∀ a ∈ info.allocations, a.sourceIdx < idx) ∧ unit ∉ j.released then
        .call (Runtime.enroll id unit data) fun e _ =>
          (.enrolled e, j.allocate id info ⟨unit, data⟩ idx (inputs st s).length)
      else .refused
    | _, _ => .refused
  | .pause id => pausePlan st j id true
  | .continueStudy id => pausePlan st j id false
  | .submitVerdicts id vs =>
    if (st.study id).isSome then
      .call (Runtime.evaluate id vs) fun e after =>
        match after.study id with
        | some s => (.status id s.status (some e) (issueReceipt s (after.evaluations id)), j)
        | none => (.done, j)
    else .refused
  | .inspect id =>
    if (st.study id).isSome then
      .call (Runtime.read id) fun v _ =>
        (.status id v.study.status (st.latestEvaluation id) (issueReceipt v.study v.evaluations), j)
    else .refused

/-- Only released units can receive outcomes. A duplicate is a no-op even on a conflicting resend. -/
def finalizePlan (A : Authority O) (st : Store) (j : Journal O) (id : StudyId)
    (d : OutcomeDelivery O) : Plan O m :=
  match st.study id, st.enrollment id d.unit with
  | some s, some e =>
    if d.unit ∈ j.released ∧ accepts st s e d.arm then
      if (j.deliveredOutcomes id d.unit d.arm).isSome then .localUpdate j
      else
        .call (Runtime.score id d.unit (scoreArm s.specification.design d.arm)
          (A.host.valuation.value d.outcome)) fun _ _ => (.done, j.record id d)
    else .refused
  | _, _ => .refused

/-- The advancing source never reissues an old unit at a new index. -/
def trustedPlan (A : Authority O) (st : Store) (j : Journal O) : TrustedMove O → Plan O m
  | .offer u data =>
    if j.offers.any (fun x => x.unit == u) then .refused
    else .localUpdate { j with offers := j.offers ++ [⟨u, data⟩] }
  | .release u => .localUpdate (j.releaseUnit u)
  | .finalizeOutcome id u a o => finalizePlan A st j id ⟨u, a, o⟩
  | .settlePrefix id =>
    match st.study id with
    | none => .refused
    | some s => .drain id (readyPrefix st s)

/-- The common dispatch for the semantics and the executable interpreter. -/
def plan (A : Authority O) (p : ProtocolState O B) : Move O → Plan O m
  | .actor a => actorPlan p.store p.journal a
  | .trusted t => trustedPlan A p.store p.journal t

/-- Successful backend admissions of every listed unit, in order, without exclusions. -/
inductive Drain (B : Storage m ε) (id : StudyId) : B.State → List Enrollment → B.State → Prop
  | nil {b} : Drain B id b [] b
  | cons {b c z e es} (first : B.Runs (Runtime.admit id e.unit) b (.ok none) c)
      (rest : Drain B id c es z) : Drain B id b (e :: es) z

/-- Successful execution. A failed backend call is never a certified post-state. -/
def Plan.Runs (p : ProtocolState O B) (r : Reply) (q : ProtocolState O B) : Plan O m → Prop
  | .refused => False
  | .localUpdate j => r = .done ∧ q = ⟨p.backend, j⟩
  | .call op finish => ∃ x b, B.Runs op p.backend (.ok x) b ∧
      r = (finish x (B.view b)).1 ∧ q = ⟨b, (finish x (B.view b)).2⟩
  | .drain id es => Drain B id p.backend es q.backend ∧ r = .done ∧ q.journal = p.journal

/-- A committed protocol move under the fixed authority. Refusals produce no receipt. -/
def ProtocolStep (A : Authority O) (p : ProtocolState O B) (move : Move O) (r : Reply)
    (q : ProtocolState O B) : Prop :=
  (plan A p move).Runs p r q

end Savi.Protocol
