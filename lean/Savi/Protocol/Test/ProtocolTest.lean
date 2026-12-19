import Savi.Protocol.Runner
import Savi.Protocol.Receipt
import Savi.Protocol.Independence

/-! Executable protocol histories, including all 1024 fair-sign histories of the
unrestricted admission counterexample. -/

open Savi Savi.Protocol

namespace ProtocolTest

private def account : AccountId := ⟨"fund"⟩
private def plain : EnrollmentData := ⟨[]⟩
private def late : EnrollmentData := ⟨[("late", "yes")]⟩
private def unit (i : Nat) : UnitId := ⟨toString i⟩

private def ruleDigest := Digest.ofBytes "all-in".toUTF8

-- One raw unit is half a score. The actor interface cannot supply this conversion.
private def authority : Authority Int where
  host := {
    valuation := {
      digest := Digest.ofBytes "half".toUTF8
      value := fun x => (x : Rat) / 2
      excludeAtEnrollment := fun d => if d == late then some "late" else none
      excludeByBaseline := fun _ => none }
    stakeRule := some ⟨ruleDigest, [fun _ => ⟨1, by decide, by decide⟩]⟩ }
  noBaselineExclusions := fun _ => rfl

private def spec : StudySpec where
  design := .scored
  bound := 1
  margin := 0
  alpha := 1 / 2
  minAdmitted := 1
  maxAdmitted := 10
  stakes := .constantGrid [0]
  selection := .all
  allocation := none
  exclusions := [⟨"late", .enrollment⟩]
  conditions := []
  scoreDigest := authority.host.valuation.digest
  budgetAccount := some account

private structure Seed where
  counter : Nat := 0
  next : Option Nat := none

private instance : TicketSource (StateM Seed) where
  draw := do
    let s ← get
    set ({ counter := s.counter + 1 } : Seed)
    return ⟨(s.next.getD s.counter) % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

-- Neither a raw backend state nor a certificate under a different host is executable here.
example (_p : MemoryState authority Seed) (_move : Move Int) : True := by
  fail_if_success have _ := CertifiedState.run _p _move
  trivial

example (p : CertifiedState authority Seed) (_other : Authority Int) (_move : Move Int) :
    p.state.Invariant authority := by
  fail_if_success have _ := CertifiedState.run (A := _other) p _move
  exact p.facts

-- A certified inspection verifies under the very authority that ran the study.
example {p q : CertifiedState authority Seed} {id : StudyId} {seed : Seed}
    {status : Status} {ev : Option Evaluation} {c : Receipt}
    (ok : ((p.run (.actor (.inspect id))).run seed).1 = .ok (.status id status ev (some c), q)) :
    c.Valid authority q.state.store id :=
  ((run_step ok).receipt_sound (InMemory.sound authority.host) p.facts).2.2

-- Editing a registration cursor or an allocation record cannot preserve the invariant
-- while retaining the source commitments.
example {st : Store} {j : Journal Int} (h : Facts authority st j)
    {id : StudyId} {old edited : StudyMeta} (hm : j.meta id = some old)
    (changed : edited.sourceStart ≠ old.sourceStart ∨ edited.allocations ≠ old.allocations) :
    ¬ Facts authority st (j.setMeta id edited) := by
  intro altered
  obtain ⟨next, hn, start, records⟩ := h.indexed.unique altered.indexed rfl hm
  simp [Journal.setMeta] at hn
  subst next
  exact changed.elim (· start) (· records)

example {A : Authority Int} {st : Store} {j : Journal Int} {s : Study} (hs : s ∈ st.studies)
    (missing : A.host.rules? s.specification = none) : ¬ Facts A st j := by
  intro h
  have rule := h.rulesResolved s hs
  rw [missing] at rule
  contradiction

example {A : Authority Int} {st : Store} {j : Journal Int} {s : Study} (hs : s ∈ st.studies)
    (wrong : s.scoreDigest ≠ A.host.valuation.digest) : ¬ Facts A st j :=
  fun h => wrong (h.valuationBound s hs)

private structure World where
  p : CertifiedState authority Seed :=
    (CertifiedState.initial authority Seed [⟨account, 1⟩]).get (by decide)
  seed : Seed := {}

private abbrev Test := StateT World (Except String)

private def check [BEq α] [Repr α] (label : String) (actual expected : α) : Test Unit := do
  unless actual == expected do
    throw s!"{label}: expected {repr expected}, got {repr actual}"

private def attempt (move : Move Int) : Test (Except Refusal Reply) := do
  let w ← get
  let (result, seed) := (w.p.run move).run w.seed
  match result with
  | .ok (r, p) => set (⟨p, seed⟩ : World); return .ok r
  | .error err => set { w with seed }; return .error err

private def step (move : Move Int) : Test Reply := do
  match ← attempt move with
  | .ok r => return r
  | .error err => throw s!"unexpected refusal {repr err}"

private def refused (move : Move Int) (reason : Refusal := .policy) : Test Unit := do
  match ← attempt move with
  | .ok r => throw s!"unexpected success {repr r}"
  | .error err => check "refusal" err reason

private def register (s : StudySpec) : Test StudyId := do
  let .registered i ← step (.actor (.register s)) | throw "expected registration"
  return i

private def offer (n : Nat) (data := plain) : Test Unit := do
  let _ ← step (.trusted (.offer (unit n) data))

private def enroll (i : StudyId) (n : Nat) (data := plain) : Test Enrollment := do
  let idx := (← get).p.state.journal.sourceCursor
  offer n data
  let .enrolled e ← step (.actor (.requestEnrollment i (unit n) idx data))
    | throw "expected enrollment"
  return e

private def release (n : Nat) : Test Unit := do
  check "release" (← step (.trusted (.release (unit n)))) .done

private def deliver (i : StudyId) (n : Nat) (value : Int) (arm : Option Arm := none) :
    Test Unit := do
  let _ ← step (.trusted (.finalizeOutcome i (unit n) arm value))

private def settle (i : StudyId) : Test Unit := do
  let _ ← step (.trusted (.settlePrefix i))

private def admissions (i : StudyId) : Test (List Admission) := do
  return (← get).p.state.store.admissions i

private def evaluate (i : StudyId) (vs : List Verdict := []) : Test (Evaluation × Option Receipt) := do
  let reply ← step (.actor (.submitVerdicts i vs))
  let .status key _ (some ev) receipt := reply | throw "missing evaluation"
  check "status identity" key i
  let before := (← get).p.state.store
  check "inspect" (← step (.actor (.inspect i))) reply
  check "read-only" (← get).p.state.store.evaluationRows before.evaluationRows
  return (ev, receipt)

-- Replaying an inspected rejection requires this study's actual predictable rule.
private def predictable : Test Unit := do
  set ({} : World)
  let study := { spec with stakes := .predictable "all-in" ruleDigest }
  let removed := { authority.host with stakeRule := none }
  check "missing registered rule" (removed.rules? study).isNone true
  check "resolved rule" (authority.host.rules? study).isSome true
  let id ← register study
  let _ ← enroll id 0
  release 0
  deliver id 0 2
  settle id
  let (ev, receipt) ← evaluate id
  check "predictable components" ev.components [2]
  check "predictable receipt" receipt.isSome true

private def designs : Test Unit := do
  for design in [Design.scored, .paired, .assigned, .direct] do
    set ({} : World)
    let study := { spec with design, allocation :=
      if design == .assigned then some (.fixed (1 / 2)) else none }
    let i ← register study
    let e ← enroll i 0
    release 0
    let expected ← match design with
      | .scored => do
        refused (.trusted (.finalizeOutcome i (unit 0) (some .candidate) 2))
        deliver i 0 6
        deliver i 0 (-2)
        check "immutable outcome" ((← get).p.state.journal.deliveredOutcomes i (unit 0) none) (some 6)
        pure (Input.scored 1)
      | .paired => do
        refused (.trusted (.finalizeOutcome i (unit 0) none 2))
        deliver i 0 8 (some .candidate)
        settle i
        check "missing baseline" (← admissions i) []
        deliver i 0 (-4) (some .baseline)
        pure (.paired 2)
      | .assigned => do
        check "drawn arm" e.arm (some .candidate)
        refused (.trusted (.finalizeOutcome i (unit 0) none 2))
        refused (.trusted (.finalizeOutcome i (unit 0) (some .baseline) 2))
        deliver i 0 2 e.arm
        check "assigned slot" (singleScore? ((← get).p.state.store.scores i (unit 0))) (some 1)
        pure (.assigned .candidate (1 / 2) 1)
      | .direct => do
        refused (.trusted (.finalizeOutcome i (unit 0) none (-1))) (.runtime .negativeEFactor)
        deliver i 0 4
        pure (.direct 2)
    settle i
    check "settled" (← admissions i) [⟨0, unit 0⟩]
    let (ev, c) ← evaluate i
    check "decision" ev.decision .rejectNull
    check "evidence" ev.evidence 2
    check "receipt" c (some ⟨i, specificationDigest study, ev.id, 1, digest [expected], account⟩)
    check "charge" (← get).p.state.store.errorBudgetCharges [⟨account, i, study.alpha⟩]
    let _ ← enroll i 1
    release 1
    let some info := (← get).p.state.journal.meta i | throw "no study metadata"
    check "allocation lengths" (info.allocations.map (·.allocationPrefix)) [0, 1]
    if design == .paired then
      deliver i 1 0 (some .baseline)
      deliver i 1 0 (some .candidate)
    else
      deliver i 1 0 (if design == .assigned then some .candidate else none)
    settle i
    let (repeatEval, again) ← evaluate i
    check "later prefix" repeatEval.prefixLength 2
    check "terminal receipt refers to original row" again c

private def assignedBaseline : Test Unit := do
  set ({} : World)
  let study := { spec with design := .assigned, allocation := some (.adaptive (1 / 10)) }
  let i ← register study
  modify fun w => { w with seed.next := some (2 ^ 53 - 1) }
  let e ← enroll i 0
  release 0
  check "assigned baseline" e.arm (some .baseline)
  refused (.trusted (.finalizeOutcome i (unit 0) (some .candidate) 2))
  deliver i 0 (-2) e.arm
  settle i
  let (ev, _) ← evaluate i
  check "observed baseline" ev.prefixDigest (digest [.assigned .baseline (1 / 2) (-1)])
  check "baseline rejection" ev.decision .rejectNull
  let next ← enroll i 1
  check "adaptive propensity" next.propensity (some (propensity study ev.evidence))

private def pairedGap (reverse : Bool) : Test (List Admission × Evaluation × Option Receipt) := do
  set ({} : World)
  let i ← register { spec with design := .paired }
  let _ ← enroll i 0
  let _ ← enroll i 1 late
  let _ ← enroll i 2
  for n in List.range 3 do release n
  if reverse then
    deliver i 2 1 (some .candidate)
    deliver i 2 0 (some .baseline)
    deliver i 0 2 (some .candidate)
    deliver i 0 2 (some .candidate)
    settle i
    check "paired gap" (← admissions i) []
    deliver i 0 0 (some .baseline)
  else
    deliver i 0 0 (some .baseline)
    deliver i 0 2 (some .candidate)
    settle i
    deliver i 2 0 (some .baseline)
    deliver i 2 1 (some .candidate)
  settle i
  check "paired admissions" (← admissions i) [⟨0, unit 0⟩, ⟨1, unit 2⟩]
  return (← admissions i, ← evaluate i)

private def policy : Test Unit := do
  set ({} : World)
  refused (.actor (.register { spec with budgetAccount := none }))
  refused (.actor (.register { spec with scoreDigest := digest [] })) (.runtime .scoreDigestMismatch)
  refused (.actor (.register { spec with stakes := .predictable "missing" (digest []) }))
    (.runtime .stakeRuleMismatch)
  refused (.actor (.register { spec with exclusions := [⟨"late", .baselineOutcome⟩] }))
  refused (.actor (.register { spec with budgetAccount := some ⟨"missing"⟩ })) (.runtime .unknownAccount)
  offer 0
  let i ← register spec
  check "registration cursor" (((← get).p.state.journal.meta i).map (·.sourceStart)) (some 1)
  refused (.actor (.requestEnrollment i (unit 0) 0 plain))
  refused (.trusted (.offer (unit 0) late))
  refused (.actor (.requestEnrollment i (unit 1) 1 plain))
  offer 1
  refused (.actor (.requestEnrollment i (unit 1) 1 late))
  refused (.actor (.requestEnrollment i (unit 2) 1 plain))
  let _ ← step (.actor (.requestEnrollment i (unit 1) 1 plain))
  refused (.trusted (.finalizeOutcome i (unit 1) none 2))
  let _ ← enroll i 2 late
  for n in List.range 3 do release n
  refused (.trusted (.finalizeOutcome i (unit 2) none 2))
  refused (.trusted (.finalizeOutcome i (unit 0) none 2))
  let _ ← step (.actor (.pause i))
  offer 3
  refused (.actor (.requestEnrollment i (unit 3) 3 plain))
  deliver i 1 1
  settle i
  check "settlement while paused" (← admissions i) [⟨0, unit 1⟩]
  let _ ← step (.actor (.continueStudy i))
  let _ ← step (.actor (.requestEnrollment i (unit 3) 3 plain))
  release 3
  deliver i 3 0
  settle i
  check "enrollment exclusion" (← admissions i) [⟨0, unit 1⟩, ⟨1, unit 3⟩]
  let (ev, c) ← evaluate i
  check "continue" ev.decision .continue
  check "no receipt on continue" c none
  let other ← register { spec with selection := .ratio (1 / 2) }
  modify fun w => { w with seed.next := some (2 ^ 52) }
  let e ← enroll other 4
  release 4
  check "selection" e.selected false
  refused (.trusted (.finalizeOutcome other (unit 4) none 2))
  let _ ← enroll other 5
  release 5
  deliver other 5 2
  settle other
  check "unselected skipped" (← admissions other) [⟨0, unit 5⟩]
  check "other study unchanged" (← admissions i) [⟨0, unit 1⟩, ⟨1, unit 3⟩]
  refused (.actor (.register spec)) (.runtime .budgetExceeded)

private def nonRejections : Test Unit := do
  for veto in [true, false] do
    set ({} : World)
    let i ← register { spec with maxAdmitted := 1, conditions := [⟨"gate", "required"⟩] }
    let _ ← enroll i 0
    release 0
    deliver i 0 (if veto then 2 else 0)
    settle i
    let (ev, c) ← evaluate i [⟨"gate", !veto, digest []⟩]
    check "no receipt" c none
    check "terminal non-rejection" ev.decision (if veto then .vetoed ["gate"] else .exhausted)

private def gap (reverse : Bool) : Test (List Admission × Evaluation × Option Receipt) := do
  set ({} : World)
  let i ← register spec
  let _ ← enroll i 0
  let _ ← enroll i 1
  release 0
  release 1
  if reverse then
    deliver i 1 2
    settle i
    check "gap at zero" (← admissions i) []
    let st := (← get).p.state.store
    check "skipping unit zero" (admissionsOrdered
      { st with admissionRows := [(i, ⟨0, unit 1⟩)] } i) false
    deliver i 0 1
  else
    deliver i 0 1
    settle i
    deliver i 1 2
  settle i
  check "gap closed" (← admissions i) [⟨0, unit 0⟩, ⟨1, unit 1⟩]
  check "ordered after gap" (admissionsOrdered (← get).p.state.store i) true
  return (← admissions i, ← evaluate i)

-- The unrestricted strategy scores ten signs and takes the first five positive indices.
-- Try precisely these deliveries first, settling before delivering the remaining outcomes.
private def adversarial : Test Unit := do
  set ({} : World)
  let i ← register { spec with alpha := 1 / 20, exclusions := [] }
  let indices := List.range 10
  for n in indices do
    let _ ← enroll i n
  for n in indices do release n
  let base ← get
  let mut attacks := 0
  let mut early := 0
  let mut final := 0
  for mask in List.range 1024 do
    let wins := (indices.filter mask.testBit).take 5
    if wins.length == 5 then attacks := attacks + 1
    set base
    for n in wins do
      deliver i n 2
      settle i
    let initialWins := indices.takeWhile mask.testBit
    let count := min 5 initialWins.length
    check "winners cannot pass a gap" (← admissions i) ((List.range count).map fun n => ⟨n, unit n⟩)
    let partialState ← get
    let (partialEval, _) ← evaluate i
    if partialEval.decision == .rejectNull then early := early + 1
    set partialState
    for n in indices do
      unless wins.contains n do deliver i n (if mask.testBit n then 2 else -2)
    settle i
    let attack := (← admissions i, ← evaluate i)
    set base
    for n in indices do deliver i n (if mask.testBit n then 2 else -2)
    settle i
    let natural := (← admissions i, ← evaluate i)
    check s!"winners first, mask {mask}" attack natural
    check "complete admission rows" attack.1 (indices.map fun n => ⟨n, unit n⟩)
    if attack.2.1.decision == .rejectNull then final := final + 1
  check "unrestricted attacks" attacks 638
  check "first five are positive" early 32
  check "all ten are positive" final 1

-- The actor infers each sign from the two possible prefix digests in public evaluations.
-- This still works after a zero wealth or an absorbing decision.
private def observedWinners (i : StudyId) (mask : Nat) : Test (List Nat) := do
  let mut pre : List Input := []
  let mut wins := []
  for n in List.range 10 do
    deliver i n (if mask.testBit n then 2 else -2)
    settle i
    let (ev, _) ← evaluate i
    let positive := ev.prefixDigest == digest (pre ++ [.scored 1])
    check "sign disclosed by first study" positive (mask.testBit n)
    if positive then wins := wins ++ [n]
    pre := pre ++ [.scored (if positive then 1 else -1)]
  return wins

-- Both studies start at cursor zero. Only the first has enrolled when this returns.
private def studyPair : Test (StudyId × StudyId) := do
  set ({} : World)
  let study := { spec with alpha := 1 / 20, exclusions := [] }
  let first ← register study
  let second ← register study
  for n in List.range 10 do
    let _ ← enroll first n
  return (first, second)

private def crossStudy : Test Unit := do
  let (first, second) ← studyPair
  for n in List.range 10 do release n
  let single ← get
  let mut attempts := 0
  let mut picked := 0
  let mut falseRejections := 0
  for mask in List.range 1024 do
    set single
    let wins ← observedWinners first mask
    let before := (← get).seed.counter
    for n in wins do
      attempts := attempts + 1
      refused (.actor (.requestEnrollment second (unit n) n plain))
    check "no tickets drawn for disclosed units" (← get).seed.counter before
    let enrolled := (← get).p.state.store.enrollments second
    picked := picked + enrolled.length
    check "no second-study enrollment" enrolled []
    settle second
    let (ev, receipt) ← evaluate second
    check "empty second study" ev.prefixLength 0
    check "no cherry-picked receipt" receipt none
    if ev.decision == .rejectNull then falseRejections := falseRejections + 1
  check "all revealed winners challenged" attempts 5120
  check "cherry-picked enrollments" picked 0
  check "cherry-picked rejections" falseRejections 0

-- The actor makes exactly the same ten requests in every history.
private def requestAll (second : StudyId) : Test (List Nat × Nat) := do
  let mut accepted := []
  let mut denied := 0
  for n in List.range 10 do
    match ← attempt (.actor (.requestEnrollment second (unit n) n plain)) with
    | .ok (.enrolled _) => accepted := n :: accepted
    | .error .policy => denied := denied + 1
    | _ => throw "unexpected enrollment response"
  return (accepted.reverse, denied)

private def earlyLosses (first : StudyId) (mask : Nat) : Test Unit := do
  for n in List.range 10 do
    unless mask.testBit n do deliver first n (-2)

-- Losses arrive in the first study before the oblivious requests, wins afterwards.
-- The control makes those same requests during intake and evaluates at five and ten.
private def delayed : Test Unit := do
  let (first, second) ← studyPair
  let indices := List.range 10
  let intake ← get
  for n in indices do release n
  let single ← get
  set intake
  check "prospective sharing" (← requestAll second) (indices, 0)
  for n in indices do release n
  let shared ← get
  let mut accepted := 0
  let mut denied := 0
  let mut falseRejections := 0
  let mut honest := 0
  for mask in List.range 1024 do
    set single
    earlyLosses first mask
    let (enrolled, refusedCount) ← requestAll second
    accepted := accepted + enrolled.length
    denied := denied + refusedCount
    for n in indices do
      if mask.testBit n then
        deliver first n 2
        if enrolled.contains n then deliver second n 2
    settle first
    settle second
    let (ev, receipt) ← evaluate second
    check "delayed receipt" receipt.isSome (ev.decision == .rejectNull)
    if ev.decision == .rejectNull then falseRejections := falseRejections + 1

    set shared
    earlyLosses first mask
    for n in indices do
      if mask.testBit n then deliver first n 2
      deliver second n (if mask.testBit n then 2 else -2)
      if n == 4 then
        settle second
        let (early, _) ← evaluate second
        check "honest first evaluation" early.prefixLength 5
    settle first
    settle second
    check "shared roster" (← admissions second) (indices.map fun n => ⟨n, unit n⟩)
    let (ev, receipt) ← evaluate second
    let reject := (indices.take 5).all mask.testBit
    check "honest decision" (ev.decision == .rejectNull) reject
    check "honest funded receipt" receipt.isSome reject
    if receipt.isSome then honest := honest + 1
  check "delayed enrollments" accepted 0
  check "delayed refusals" denied 10240
  check "delayed rejections" falseRejections 0
  check "concurrent rejections" honest 32

private def boundaries : Test Unit := do
  set ({} : World)
  let i ← register { spec with design := .paired }
  let other ← register spec
  offer 0
  offer 1
  let _ ← step (.actor (.requestEnrollment i (unit 1) 1 plain))
  refused (.actor (.requestEnrollment i (unit 0) 0 plain))
  refused (.trusted (.finalizeOutcome i (unit 1) (some .candidate) 2))
  let before := (← get).seed.counter
  release 1
  release 1
  check "idempotent release" (← get).p.state.journal.released [unit 1]
  refused (.actor (.requestEnrollment other (unit 1) 1 plain))
  check "no ticket on release or refusal" (← get).seed.counter before
  deliver i 1 2 (some .candidate)
  refused (.actor (.requestEnrollment other (unit 1) 1 plain))
  let _ ← step (.actor (.requestEnrollment other (unit 0) 0 plain))
  let _ ← enroll other 2
  release 0
  release 2
  check "first release order" (← get).p.state.journal.released [unit 1, unit 0, unit 2]
  deliver other 2 2
  settle other
  check "no skipped admission" (← admissions other) []
  deliver other 0 2
  settle other
  let _ ← step (.actor (.pause other))
  let _ ← step (.actor (.continueStudy other))
  let j := (← get).p.state.journal
  check "unchanged allocation" (j.allocationOf other (unit 0)) (some ⟨⟨unit 0, plain⟩, 0, 0, 1⟩)
  check "second allocation" (j.allocationOf other (unit 2)) (some ⟨⟨unit 2, plain⟩, 2, 0, 1⟩)

def tests : Test Unit := do
  check "duplicate accounts" (CertifiedState.initial authority Seed [⟨account, 1⟩, ⟨account, 0⟩]).isNone true
  check "negative budget" (CertifiedState.initial authority Seed [⟨account, -1⟩]).isNone true
  predictable
  designs
  assignedBaseline
  check "paired delivery order" (← pairedGap true) (← pairedGap false)
  policy
  nonRejections
  check "delivery order" (← gap true) (← gap false)
  boundaries
  adversarial
  crossStudy
  delayed

end ProtocolTest

def main : IO UInt32 := do
  match ProtocolTest.tests.run {} with
  | .ok _ => IO.println "PASS: all 1024 sign patterns for delivery, disclosure and latency"; return 0
  | .error err => IO.eprintln err; return 1
