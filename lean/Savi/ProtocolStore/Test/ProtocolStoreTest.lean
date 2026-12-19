import Savi.Protocol.Receipt
import Savi.ProtocolStore.Check
import Savi.ProtocolStore.Soundness
import Test.ProtocolEmulator

/-!
Tests of the protocol over the store that need no database, on exact
rationals: the built-in codecs of outcomes, the JSON text of enrollment data
and the codecs of the journal's rows, on the values the protocol writes and
on stored values no codec writes; the emulator of the protocol's checked
queries (`Test.ProtocolEmulator`), whose tables keep the order of insertion
and whose selects sort as the queries order their rows, loading rows
inserted against the order of their keys, refusing rows against the keys of
their relations and keeping or discarding what a transaction wrote while the
tickets it drew stay drawn; and the moves of the protocol through
`runMoveWith` over
the emulator beside the in-memory certified runner on one tape of tickets,
for every design, comparing after each move the replies, the rows of the
store, the journal and the tickets drawn, and evaluating the run-checkable
predicates on the journal each history leaves. Every failure is printed and
the process exits nonzero.
-/

open Savi Savi.Store Savi.Protocol Savi.ProtocolStore

namespace ProtocolStoreTest

/-- Runs checks while accumulating the names of the failed ones. -/
abbrev Check := StateT (Array String) IO

/-- Records `name` as failed unless `ok`. -/
def check (name : String) (ok : Bool) : Check Unit :=
  unless ok do modify (·.push name)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  unless actual == expected do
    modify (·.push s!"{name}: expected {repr expected}, got {repr actual}")

/-- The table, the column and the reason of a failure on a stored value no
codec writes. -/
def corrupt? {α : Type} : Except Store.Error α → Option (String × String × String)
  | .error (.corrupt table column reason) => some (table, column, reason)
  | _ => none

/-- The constraint or the query a refused write names. -/
def writeRefused? {α : Type} : Except Store.Error α → Option String
  | .error (.writeRefused name) => some name
  | _ => none

/-! ### Fixtures -/

/-- The outcomes of the fixtures: rationals as the bytes of their JSON text. -/
abbrev codec : OutcomeCodec Rat := OutcomeCodec.rat

/-- The error budget account of the fixtures. -/
def account : AccountId := ⟨"fund"⟩

/-- Enrollment data no rule reads. -/
def plain : EnrollmentData := ⟨[]⟩

/-- Enrollment data the host excludes under the rule `"late"`. -/
def late : EnrollmentData := ⟨[("late", "yes")]⟩

/-- The unit of a number. -/
def unit (i : Nat) : UnitId := ⟨toString i⟩

/-- The identity of the host's predictable stake rule. -/
def ruleDigest : Digest := Digest.ofBytes "all-in".toUTF8

/-- An authority of its own: half an outcome is a score, late units are
excluded at enrollment and no rule reads a baseline. -/
def authority : Authority Rat where
  host := {
    valuation := {
      digest := Digest.ofBytes "half".toUTF8
      value := fun x => x / 2
      excludeAtEnrollment := fun d => if d == late then some "late" else none
      excludeByBaseline := fun _ => none }
    stakeRule := some ⟨ruleDigest, [fun _ => ⟨1, by decide, by decide⟩]⟩ }
  noBaselineExclusions := fun _ => rfl

/-- A funded scored study that rejects on one full score. -/
def spec : StudySpec where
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

/-- The budget that funds two studies of `spec`. -/
def budgets : List ErrorBudget := [⟨account, 1⟩]

/-- The tape of tickets with the given values. -/
def tape (values : Nat → Nat) (n : Nat) : Ticket := ⟨values n % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

/-- The tape that counts, but for one ticket. -/
def tapeWith (position value : Nat) : Nat → Ticket :=
  tape fun n => if n == position then value else n

/-! ### Codecs -/

/-- The built-in codecs of outcomes: every outcome through its bytes, and
bytes no codec writes. -/
def outcomeTests : Check Unit := do
  let stored : ByteArray := ⟨#[0, 255, 7]⟩
  checkEq "outcome: bytes as themselves"
    ((OutcomeCodec.bytes.decode (OutcomeCodec.bytes.encode stored)).toOption.map (·.data))
    (some #[0, 255, 7])
  checkEq "outcome: the unit as no bytes" (OutcomeCodec.unit.encode ()).size 0
  check "outcome: the unit of any bytes" (OutcomeCodec.unit.decode stored).toOption.isSome
  for s in ["", "plain", "naïve ✓ \"quoted\"\n"] do
    checkEq s!"outcome: the string {repr s}"
      (OutcomeCodec.string.decode (OutcomeCodec.string.encode s)).toOption (some s)
  checkEq "outcome: a string of bytes that are not UTF-8"
    (corrupt? (OutcomeCodec.string.decode ⟨#[0xff]⟩))
    (some ("protocol_deliveries", "outcome", "not UTF-8"))
  for q in [(0 : Rat), 1, -7 / 3, 22 / 7, 1 / 9007199254740993] do
    checkEq s!"outcome: the rational {q}"
      (OutcomeCodec.rat.decode (OutcomeCodec.rat.encode q)).toOption (some q)
  checkEq "outcome: the text of a rational" (OutcomeCodec.ratToText (-7 / 3)) "[-7,3]"
  checkEq "outcome: a rational not in lowest terms"
    (OutcomeCodec.ratOfText "[2, 4]").toOption (some (1 / 2))
  checkEq "outcome: a rational with denominator zero" (corrupt? (OutcomeCodec.ratOfText "[1,0]"))
    (some ("protocol_deliveries", "outcome", "denominator not positive"))
  checkEq "outcome: a rational of one integer" (corrupt? (OutcomeCodec.ratOfText "[1]"))
    (some ("protocol_deliveries", "outcome", "not a rational"))
  checkEq "outcome: a rational of bytes that are not UTF-8"
    (corrupt? (OutcomeCodec.rat.decode ⟨#[0xff]⟩))
    (some ("protocol_deliveries", "outcome", "not UTF-8"))

/-- The JSON text of enrollment data, with the spacing `jsonb` yields, and
text that is not enrollment data. -/
def dataTests : Check Unit := do
  for d in [plain, late, ⟨[("k\"ey", "v\\al\nue ✓"), ("", ""), ("late", "no"), ("late", "yes")]⟩] do
    checkEq s!"data: {repr d} through its text" (dataOfText? (dataToText d)).toOption (some d)
  checkEq "data: the text of no attribute" (dataToText plain) "[]"
  checkEq "data: the text of one attribute" (dataToText late) "[[\"late\",\"yes\"]]"
  checkEq "data: the spacing of jsonb" (dataOfText? "[[\"late\", \"yes\"]]").toOption (some late)
  checkEq "data: an object" (corrupt? (dataOfText? "{}"))
    (some ("protocol_offers", "data", "not an array"))
  checkEq "data: an attribute without a value" (corrupt? (dataOfText? "[[\"late\"]]"))
    (some ("protocol_offers", "data", "not a pair of strings"))
  checkEq "data: an attribute of a number" (corrupt? (dataOfText? "[[\"late\",1]]"))
    (some ("protocol_offers", "data", "not a pair of strings"))
  checkEq "data: text that is not JSON" ((corrupt? (dataOfText? "[")).map fun x => (x.1, x.2.1))
    (some ("protocol_offers", "data"))

/-- The value the row of the given columns decodes to; refused by `check`
when the columns fail the checks of the relation. -/
def decoded {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    (decode : { d // valid d } → Except Store.Error α) (data : δ) : Except Store.Error α :=
  (Emulator.stored decode data).map (·.value)

/-- A delivery as its columns. -/
def columns (d : Delivery Rat) : StudyId × UnitId × Option Arm × Rat :=
  (d.study, d.unit, d.arm, d.outcome)

/-- The codecs of the journal's rows: the parameters of each insert as the
row its select returns, at the bounds of the integer columns, and rows no
insert writes. -/
def rowTests : Check Unit := do
  let top := 2 ^ 63 - 1
  let record : AllocationRecord := ⟨⟨unit 7, late⟩, top, 3, 0⟩
  checkEq "row: an offer"
    ((offerParams top ⟨unit 7, late⟩ >>= fun p =>
      decoded offerOfRow ⟨p.sourceIdx, p.unitId, p.data⟩).toOption)
    (some (top, ⟨unit 7, late⟩))
  check "row: an offer beyond the index column"
    (offerParams (top + 1) ⟨unit 7, late⟩).toOption.isNone
  checkEq "row: an offer under a negative index"
    (writeRefused? (decoded offerOfRow ⟨-1, "7", "[]"⟩)) (some "check")
  checkEq "row: an offer of data that is not JSON"
    ((corrupt? (decoded offerOfRow ⟨0, "7", "late"⟩)).map fun x => (x.1, x.2.1))
    (some ("protocol_offers", "data"))
  checkEq "row: a release"
    ((releaseParams top (unit 7) >>= fun p => decoded releaseOfRow ⟨p.seq, p.unitId⟩).toOption)
    (some (top, unit 7))
  checkEq "row: a study"
    ((metaParams ⟨"s"⟩ top true >>= fun p =>
      decoded metaOfRow ⟨p.studyId, p.sourceStart, p.paused⟩).toOption)
    (some (⟨"s"⟩, top, true))
  checkEq "row: an allocation joined with the data of its offer"
    ((allocationParams ⟨"s"⟩ 4 record >>= fun p =>
      decoded allocationOfRow
        ⟨p.studyId, p.ordinal, p.unitId, p.sourceIdx, p.allocationPrefix, p.deliveryCount,
          dataToText late⟩).toOption)
    (some (⟨"s"⟩, 4, record))
  checkEq "row: a registration commitment"
    ((commitmentParams 5 ⟨"s"⟩ (.registration 2) 0 >>= fun p =>
      decoded commitmentOfRow
        ⟨some p.seq, some p.studyId, some p.kind, p.sourceStart, p.allocationOrdinal, none, none,
          none, none, none⟩).toOption)
    (some (5, ⟨"s"⟩, .registration 2))
  checkEq "row: an allocation commitment joined with its allocation"
    ((commitmentParams 6 ⟨"s"⟩ (.allocation record) 4 >>= fun p =>
      allocationParams ⟨"s"⟩ 4 record >>= fun a =>
      decoded commitmentOfRow
        ⟨some p.seq, some p.studyId, some p.kind, p.sourceStart, p.allocationOrdinal,
          some a.unitId, some a.sourceIdx, some a.allocationPrefix, some a.deliveryCount,
          some (dataToText late)⟩).toOption)
    (some (6, ⟨"s"⟩, .allocation record))
  checkEq "row: a commitment without a position"
    (corrupt? (decoded commitmentOfRow
      ⟨none, some "s", some "registration", some 2, none, none, none, none, none, none⟩))
    (some ("protocol_commitments", "seq", "missing"))
  checkEq "row: an allocation commitment without its allocation"
    (corrupt? (decoded commitmentOfRow
      ⟨some 0, some "s", some "allocation", none, some 4, none, none, none, none, none⟩))
    (some ("protocol_commitments", "kind", "not a commitment"))
  checkEq "row: a commitment of another kind"
    (corrupt? (decoded commitmentOfRow
      ⟨some 0, some "s", some "release", some 2, none, none, none, none, none, none⟩))
    (some ("protocol_commitments", "kind", "not a commitment"))
  for arm in [none, some Arm.candidate, some Arm.baseline] do
    checkEq s!"row: a delivery of arm {repr arm}"
      ((deliveryParams codec top ⟨⟨unit 7, arm, -7 / 3⟩, ⟨"s"⟩⟩ >>= fun p =>
        decoded (deliveryOfRow codec) ⟨p.seq, p.studyId, p.unitId, p.arm, p.outcome⟩).toOption.map
        fun x => (x.1, columns x.2))
      (some (top, ⟨"s"⟩, unit 7, arm, -7 / 3))
  checkEq "row: a delivery of bytes its codec does not write"
    ((corrupt? (decoded (deliveryOfRow codec) ⟨0, "s", "7", none, "seven".toUTF8⟩)).map
      fun x => (x.1, x.2.1))
    (some ("protocol_deliveries", "outcome"))

/-! ### The emulator of the checked queries -/

open ProtocolEmulator (Emu State session backend)

/-- A study registered with the runtime alone, on the emulator. -/
def registerStudy (s : StudySpec) : Emu codec StudyId :=
  (Runtime.register s : SqlRuntime (backend (codec := codec)).toSqlBackend authority.host StudyId)

/-- The rows of the protocol tables of the emulator, in the order of insertion. -/
def tableRows (d : State codec) :=
  (d.offers.map (·.value), d.releases.map (·.value), d.studies.map (·.value),
    d.allocations.map (·.value), d.commitments.map (·.value),
    d.deliveries.map fun x => (x.value.1, columns x.value.2))

/-- The rows of decoded rows, deliveries by their columns. -/
def loadedRows (r : Rows Rat) :=
  (r.offers, r.releases, r.studies, r.allocations, r.commitments,
    r.deliveries.map fun x => (x.1, columns x.2))

/-- The allocation of the unit offered at an index. -/
def allocated (idx allocationPrefix deliveryCount : Nat) (data : EnrollmentData := plain) :
    AllocationRecord :=
  ⟨⟨unit idx, data⟩, idx, allocationPrefix, deliveryCount⟩

/-- Inserts against the order of the keys: two studies of the runtime, the
later identity first; the offers at the indices `2`, `0` and `1`; the
releases at the positions `1` and `0`; the allocations of the ordinals `1`
and `0` of the later study around one of the earlier; their commitments at
the positions `3`, `1`, `4`, `0` and `2`; and the deliveries at the positions
`2`, `0` and `1`. Returns the studies in the order of their identities, with
the rows and the tables a load reads. -/
def unordered : Emu codec (StudyId × StudyId × Rows Rat × Tables Rat) := do
  let q := session (codec := codec)
  let a ← registerStudy spec
  let b ← registerStudy spec
  let (lo, hi) := if a.value < b.value then (a, b) else (b, a)
  let _ ← q.insertProtocolOffer (← MonadExcept.ofExcept (offerParams 2 ⟨unit 2, plain⟩))
  let _ ← q.insertProtocolOffer (← MonadExcept.ofExcept (offerParams 0 ⟨unit 0, late⟩))
  let _ ← q.insertProtocolOffer (← MonadExcept.ofExcept (offerParams 1 ⟨unit 1, plain⟩))
  let _ ← q.insertProtocolRelease (← MonadExcept.ofExcept (releaseParams 1 (unit 1)))
  let _ ← q.insertProtocolRelease (← MonadExcept.ofExcept (releaseParams 0 (unit 0)))
  let _ ← q.insertProtocolStudy (← MonadExcept.ofExcept (metaParams hi 1 true))
  let _ ← q.insertProtocolStudy (← MonadExcept.ofExcept (metaParams lo 0 false))
  let _ ← q.insertProtocolAllocation
    (← MonadExcept.ofExcept (allocationParams hi 1 (allocated 2 1 2)))
  let _ ← q.insertProtocolAllocation
    (← MonadExcept.ofExcept (allocationParams lo 0 (allocated 0 0 0 late)))
  let _ ← q.insertProtocolAllocation
    (← MonadExcept.ofExcept (allocationParams hi 0 (allocated 1 0 1)))
  let _ ← q.insertProtocolCommitment
    (← MonadExcept.ofExcept (commitmentParams 3 hi (.allocation (allocated 2 1 2)) 1))
  let _ ← q.insertProtocolCommitment
    (← MonadExcept.ofExcept (commitmentParams 1 hi (.registration 1) 0))
  let _ ← q.insertProtocolCommitment
    (← MonadExcept.ofExcept (commitmentParams 4 lo (.allocation (allocated 0 0 0 late)) 0))
  let _ ← q.insertProtocolCommitment
    (← MonadExcept.ofExcept (commitmentParams 0 lo (.registration 0) 0))
  let _ ← q.insertProtocolCommitment
    (← MonadExcept.ofExcept (commitmentParams 2 hi (.allocation (allocated 1 0 1)) 0))
  let _ ← q.insertProtocolDelivery
    (← MonadExcept.ofExcept (deliveryParams codec 2 ⟨⟨unit 1, none, 3 / 2⟩, hi⟩))
  let _ ← q.insertProtocolDelivery
    (← MonadExcept.ofExcept (deliveryParams codec 0 ⟨⟨unit 0, some .baseline, -1⟩, lo⟩))
  let _ ← q.insertProtocolDelivery
    (← MonadExcept.ofExcept (deliveryParams codec 1 ⟨⟨unit 0, some .candidate, 1⟩, lo⟩))
  let rows ← loadRowsWith q codec
  let tables ← loadTablesWith q codec
  pure (lo, hi, rows, tables)

/-- Rows inserted against the order of their keys stay in the order of
insertion in their tables and come back from every select of the protocol in
the order of its `ORDER BY`, so a load reads them, and the tables the
contract speaks of hold them, in the order of their keys. -/
def orderTests : Check Unit := do
  match (ProtocolEmulator.initial codec budgets (tape id)).toOption.map
    (ProtocolEmulator.run unordered) with
  | some (.ok (lo, hi, rows, tables), d) =>
    let early := allocated 0 0 0 late
    let first := allocated 1 0 1
    let second := allocated 2 1 2
    check "order: the identities differ" (lo.value < hi.value)
    checkEq "order: the rows as inserted" (tableRows d)
      ([(2, ⟨unit 2, plain⟩), (0, ⟨unit 0, late⟩), (1, ⟨unit 1, plain⟩)],
        [(1, unit 1), (0, unit 0)],
        [(hi, 1, true), (lo, 0, false)],
        [(hi, 1, second), (lo, 0, early), (hi, 0, first)],
        [(3, hi, .allocation second), (1, hi, .registration 1), (4, lo, .allocation early),
          (0, lo, .registration 0), (2, hi, .allocation first)],
        [(2, hi, unit 1, none, 3 / 2), (0, lo, unit 0, some .baseline, -1),
          (1, lo, unit 0, some .candidate, 1)])
    checkEq "order: the rows as selected" (loadedRows rows)
      ([(0, ⟨unit 0, late⟩), (1, ⟨unit 1, plain⟩), (2, ⟨unit 2, plain⟩)],
        [(0, unit 0), (1, unit 1)],
        [(lo, 0, false), (hi, 1, true)],
        [(lo, 0, early), (hi, 0, first), (hi, 1, second)],
        [(0, lo, .registration 0), (1, hi, .registration 1), (2, hi, .allocation first),
          (3, hi, .allocation second), (4, lo, .allocation early)],
        [(0, lo, unit 0, some .baseline, -1), (1, lo, unit 0, some .candidate, 1),
          (2, hi, unit 1, none, 3 / 2)])
    checkEq "order: the offers a load reads" tables.offers rows.offers
    checkEq "order: the studies a load reads" [tables.studies lo, tables.studies hi]
      [some (0, false), some (1, true)]
    checkEq "order: the allocations a load reads" [tables.allocations lo, tables.allocations hi]
      [[(0, early)], [(0, first), (1, second)]]
    let held := ProtocolEmulator.tables d
    checkEq "order: the tables the emulator holds"
      (held.offers, held.releases, [held.studies lo, held.studies hi],
        [held.allocations lo, held.allocations hi], held.commitments,
        held.deliveries.map fun x => (x.1, columns x.2))
      (tables.offers, tables.releases, [tables.studies lo, tables.studies hi],
        [tables.allocations lo, tables.allocations hi], tables.commitments,
        tables.deliveries.map fun x => (x.1, columns x.2))
    checkEq "order: the journal the tables hold"
      (tables.journal.offers, tables.journal.released,
        (tables.journal.meta hi).map (·.allocations), tables.journal.commitments.map (·.1))
      ([⟨unit 0, late⟩, ⟨unit 1, plain⟩, ⟨unit 2, plain⟩], [unit 0, unit 1],
        some [first, second], [lo, hi, hi, hi, lo])
  | some (.error e, _) => check s!"order: the rows are inserted: {repr e}" false
  | none => check "order: the initial state" false

/-- What a write on the emulator after `unordered` reports: the constraint
that refuses it, or the tag of its command. -/
def after (write : StudyId → StudyId → Emu codec Pgx.Typed.CommandResult) : Option String :=
  (ProtocolEmulator.initial codec budgets (tape id)).toOption.map fun d =>
    match (ProtocolEmulator.run (unordered >>= fun x => write x.1 x.2.1) d).1 with
    | .ok result => result.tag
    | .error (.writeRefused name) => name
    | .error e => s!"{repr e}"

/-- The emulator holds the keys of the relations: a row against a primary
key, a unique key, a foreign key or the shape of a commitment is refused by
the name of its constraint, and the pause flag of a study is updated in one
row or in none. -/
def keyTests : Check Unit := do
  let q := session (codec := codec)
  let refusedBy (name : String) (constraint : String)
      (write : StudyId → StudyId → Emu codec Pgx.Typed.CommandResult) : Check Unit :=
    checkEq s!"keys: {name}" (after write) (some constraint)
  refusedBy "an offer at a stored index" "protocol_offers_pkey" fun _ _ => do
    q.insertProtocolOffer (← MonadExcept.ofExcept (offerParams 1 ⟨unit 9, plain⟩))
  refusedBy "an offer of an offered unit" "protocol_offers_unit_id_key" fun _ _ => do
    q.insertProtocolOffer (← MonadExcept.ofExcept (offerParams 3 ⟨unit 1, late⟩))
  refusedBy "a release at a stored position" "protocol_releases_pkey" fun _ _ => do
    q.insertProtocolRelease (← MonadExcept.ofExcept (releaseParams 0 (unit 2)))
  refusedBy "a release of a released unit" "protocol_releases_unit_id_key" fun _ _ => do
    q.insertProtocolRelease (← MonadExcept.ofExcept (releaseParams 2 (unit 0)))
  refusedBy "a study stored twice" "protocol_studies_pkey" fun lo _ => do
    q.insertProtocolStudy (← MonadExcept.ofExcept (metaParams lo 2 false))
  refusedBy "a study the runtime does not store" "protocol_studies_study_id_fkey" fun _ _ => do
    q.insertProtocolStudy (← MonadExcept.ofExcept (metaParams ⟨"missing"⟩ 0 false))
  refusedBy "an allocation at a stored ordinal" "protocol_allocations_pkey" fun _ hi => do
    q.insertProtocolAllocation (← MonadExcept.ofExcept (allocationParams hi 1 (allocated 0 0 0)))
  refusedBy "an allocation of an allocated unit" "protocol_allocations_study_id_unit_id_key"
    fun _ hi => do
      q.insertProtocolAllocation (← MonadExcept.ofExcept (allocationParams hi 2 (allocated 2 0 0)))
  refusedBy "an allocation of a study not registered" "protocol_allocations_study_id_fkey"
    fun _ _ => do
      q.insertProtocolAllocation
        (← MonadExcept.ofExcept (allocationParams ⟨"missing"⟩ 0 (allocated 0 0 0)))
  refusedBy "an allocation at an index not offered" "protocol_allocations_source_idx_fkey"
    fun lo _ => do
      q.insertProtocolAllocation (← MonadExcept.ofExcept (allocationParams lo 1 (allocated 3 0 0)))
  refusedBy "a commitment at a stored position" "protocol_commitments_pkey" fun lo _ => do
    q.insertProtocolCommitment (← MonadExcept.ofExcept (commitmentParams 4 lo (.registration 0) 0))
  refusedBy "a commitment of a study not registered" "protocol_commitments_study_id_fkey"
    fun _ _ => do
      q.insertProtocolCommitment
        (← MonadExcept.ofExcept (commitmentParams 5 ⟨"missing"⟩ (.registration 0) 0))
  refusedBy "a commitment of no allocation" "protocol_commitments_allocation_fkey" fun lo _ => do
    q.insertProtocolCommitment
      (← MonadExcept.ofExcept (commitmentParams 5 lo (.allocation (allocated 1 0 0)) 1))
  refusedBy "a registration commitment naming an ordinal" "protocol_commitments_kind"
    fun lo _ => do
      let p ← MonadExcept.ofExcept (commitmentParams 5 lo (.registration 0) 0)
      q.insertProtocolCommitment { p with allocationOrdinal := some 0 }
  refusedBy "a commitment of another kind" "protocol_commitments_kind" fun lo _ => do
    let p ← MonadExcept.ofExcept (commitmentParams 5 lo (.registration 0) 0)
    q.insertProtocolCommitment { p with kind := "release" }
  refusedBy "a delivery at a stored position" "protocol_deliveries_pkey" fun _ hi => do
    q.insertProtocolDelivery
      (← MonadExcept.ofExcept (deliveryParams codec 2 ⟨⟨unit 2, none, 0⟩, hi⟩))
  refusedBy "a second delivery of a study, unit and arm"
    "protocol_deliveries_study_id_unit_id_arm_key" fun _ hi => do
      q.insertProtocolDelivery
        (← MonadExcept.ofExcept (deliveryParams codec 3 ⟨⟨unit 1, none, 0⟩, hi⟩))
  refusedBy "a delivery of a study the runtime does not store"
    "protocol_deliveries_study_id_fkey" fun _ _ => do
      q.insertProtocolDelivery
        (← MonadExcept.ofExcept (deliveryParams codec 3 ⟨⟨unit 1, none, 0⟩, ⟨"missing"⟩⟩))
  checkEq "keys: the other arm of a delivered unit is delivered"
    (after fun lo _ => do
      q.insertProtocolDelivery
        (← MonadExcept.ofExcept (deliveryParams codec 3 ⟨⟨unit 0, none, 0⟩, lo⟩)))
    (some "INSERT 0 1")
  checkEq "keys: the pause flag of a registered study"
    (after fun lo _ => q.updateProtocolPaused { studyId := lo.value, paused := true })
    (some "UPDATE 1")
  checkEq "keys: the pause flag of a study not registered"
    (after fun _ _ => q.updateProtocolPaused { studyId := "missing", paused := true })
    (some "UPDATE 0")
  let flags : Emu codec (List (Option (Nat × Bool))) := do
    let x ← unordered
    let _ ← q.updateProtocolPaused { studyId := x.1.value, paused := true }
    let _ ← q.updateProtocolPaused { studyId := x.2.1.value, paused := false }
    let tables ← loadTablesWith q codec
    pure [tables.studies x.1, tables.studies x.2.1]
  checkEq "keys: the pause flags a load reads after their updates"
    ((ProtocolEmulator.initial codec budgets (tape id)).toOption.bind fun d =>
      (ProtocolEmulator.run flags d).1.toOption)
    (some [some (0, true), some (1, false)])

/-- A transaction body that registers a study with the runtime, inserts an
offer and draws a ticket, and then fails when asked to. -/
def writes (fail : Bool) (s : Unit) : Emu codec Unit := do
  let _ ← (Runtime.register spec :
    SessionRuntime (backend (codec := codec)).toSqlBackend authority.host StudyId) s
  let _ ← session.insertProtocolOffer (← MonadExcept.ofExcept (offerParams 0 ⟨unit 0, plain⟩))
  let _ ← (TicketSource.draw : Emu codec Ticket)
  if fail then throw refusedPolicy

/-- The protocol lock returns its row. A writing transaction keeps the rows
of the store and of the journal its body wrote when the body returns and
discards them when it fails; a read-only transaction discards them; the
tickets a body drew stay drawn either way. -/
def transactionTests : Check Unit := do
  match (ProtocolEmulator.initial codec budgets (tape id)).toOption with
  | none => check "transaction: the initial state" false
  | some d =>
    checkEq "transaction: the row of the protocol lock"
      ((ProtocolEmulator.run (session.lockProtocol {}) d).1.toOption.map
        fun row => row.map (·.val.id))
      (some (some 1))
    check "transaction: the protocol lock is taken"
      (ProtocolEmulator.run (lockWith session) d).1.toOption.isSome
    for (readOnly, fail, kept) in
        [(false, false, 1), (false, true, 0), (true, false, 0), (true, true, 0)] do
      let (result, after) := ProtocolEmulator.run (backend.transact readOnly (writes fail)) d
      checkEq s!"transaction: read-only {readOnly}, failing {fail}"
        (result.toOption.isSome, after.rt.studies.length, after.rt.charges.length,
          after.offers.length, after.drawn)
        (!fail, kept, kept, kept, 4)

/-! ### The moves of the protocol -/

/-- A tape of tickets and the number drawn from it: the entropy of the
in-memory runner. -/
structure Seed where
  raw : Nat → Ticket
  drawn : Nat := 0

instance : TicketSource (StateM Seed) where
  draw := modifyGet fun s => (s.raw s.drawn, { s with drawn := s.drawn + 1 })

/-- The emulator beside the in-memory certified runner, on one tape. -/
structure World where
  db : State codec
  mem : CertifiedState authority Seed
  seed : Seed

/-- Both runners before any move, on a tape. -/
def World.initial (raw : Nat → Ticket) : Option World := do
  let db ← (ProtocolEmulator.initial codec budgets raw).toOption
  let mem ← CertifiedState.initial authority Seed budgets
  pure ⟨db, mem, ⟨raw, 0⟩⟩

/-- A history of moves on both runners that stops at its first failure. -/
abbrev Flow := StateT World (Except String)

/-- Fails unless `actual` equals `expected`. -/
def expect [BEq α] [Repr α] (label : String) (actual expected : α) : Flow Unit :=
  unless actual == expected do
    throw s!"{label}: expected {repr expected}, got {repr actual}"

/-- The rows of a store. -/
def storeRows (st : Store) :=
  (st.studies, st.enrollmentRows, st.scoreRows, st.admissionRows, st.exclusionRows,
    st.evaluationRows, st.errorBudgets, st.errorBudgetCharges)

/-- A journal, its study index at the given studies. -/
def journalRows (j : Journal Rat) (ids : List StudyId) :=
  (j.offers, j.commitments, j.released, j.deliveries.map columns, ids.map j.meta)

/-- The runners hold the same rows of the store and the same journal and
have drawn the same tickets. -/
def agree (label : String) : Flow Unit := do
  let w ← get
  let ids := w.mem.state.store.studies.map (·.id)
  expect s!"{label}: the tickets drawn as in memory" w.db.drawn w.seed.drawn
  expect s!"{label}: the rows of the store as in memory" (storeRows w.db.rt.view)
    (storeRows w.mem.state.store)
  expect s!"{label}: the journal as in memory"
    (journalRows (ProtocolEmulator.tables w.db).journal ids)
    (journalRows w.mem.state.journal ids)

/-- Runs a move on both runners: through `runMoveWith` over the emulator and
on the certified state in memory. -/
def attempt (move : Move Rat) : Flow (Except Store.Error Reply × Except Refusal Reply) := do
  let w ← get
  let stored := ProtocolEmulator.run (runMoveWith backend authority codec move) w.db
  let (result, seed) := (w.mem.run move).run w.seed
  match result with
  | .ok (reply, mem) =>
    set (⟨stored.2, mem, seed⟩ : World)
    return (stored.1, .ok reply)
  | .error refusal =>
    set ({ w with db := stored.2, seed } : World)
    return (stored.1, .error refusal)

/-- A move both runners commit with one reply, after which they agree. -/
def step (label : String) (move : Move Rat) : Flow Reply := do
  match ← attempt move with
  | (.ok stored, .ok reply) =>
    expect s!"{label}: the reply as in memory" stored reply
    agree label
    return stored
  | (.error e, _) => throw s!"{label}: refused over the emulator: {repr e}"
  | (_, .error refusal) => throw s!"{label}: refused in memory: {repr refusal}"

/-- A move both runners refuse: in memory by `reason`, over the emulator by
`stored`, which leaves the rows of the store and of the journal as they are
and keeps drawn the `tickets` its transaction drew. -/
def refused (label : String) (move : Move Rat) (reason : Refusal := .policy)
    (stored : Refusal := reason) (tickets : Nat := 0) : Flow Unit := do
  let before := (← get).db
  match ← attempt move with
  | (.error e, .error refusal) =>
    let d := (← get).db
    expect s!"{label}: the refusal over the emulator" (refusal? e) (some stored)
    expect s!"{label}: the refusal in memory" refusal reason
    expect s!"{label}: the rows of the store untouched" (storeRows d.rt.view)
      (storeRows before.rt.view)
    expect s!"{label}: the rows of the journal untouched" (tableRows d) (tableRows before)
    expect s!"{label}: the tickets drawn stay drawn" d.drawn (before.drawn + tickets)
    agree label
  | (.ok reply, _) => throw s!"{label}: committed over the emulator: {repr reply}"
  | (_, .ok reply) => throw s!"{label}: committed in memory: {repr reply}"

/-- A move both runners commit without a row written or a ticket drawn. -/
def unchanged (label : String) (move : Move Rat) : Flow Unit := do
  let before := (← get).db
  expect s!"{label}: the reply" (← step label move) .done
  let d := (← get).db
  expect s!"{label}: the rows of the store untouched" (storeRows d.rt.view)
    (storeRows before.rt.view)
  expect s!"{label}: the rows of the journal untouched" (tableRows d) (tableRows before)
  expect s!"{label}: no ticket drawn" d.drawn before.drawn

/-- Registers a study. -/
def register (s : StudySpec) : Flow StudyId := do
  let .registered i ← step "register" (.actor (.register s)) | throw "register: no identity"
  return i

/-- The source offers a unit. -/
def offer (n : Nat) (data := plain) : Flow Unit := do
  expect s!"offer {n}" (← step s!"offer {n}" (.trusted (.offer (unit n) data))) .done

/-- Offers a unit and enrolls it at its source index, under the next ticket
of the tape. -/
def enroll (i : StudyId) (n : Nat) (data := plain) : Flow Enrollment := do
  let idx := (ProtocolEmulator.tables (← get).db).offers.length
  offer n data
  let d := (← get).db
  let .enrolled e ← step s!"enroll {n}" (.actor (.requestEnrollment i (unit n) idx data))
    | throw s!"enroll {n}: no enrollment"
  expect s!"enroll {n}: the next ticket of the tape" e.ticket (d.raw d.drawn)
  return e

/-- The source closes the intake of a unit. -/
def release (n : Nat) : Flow Unit := do
  expect s!"release {n}" (← step s!"release {n}" (.trusted (.release (unit n)))) .done

/-- The source finalizes an outcome of a unit. -/
def deliver (i : StudyId) (n : Nat) (value : Rat) (arm : Option Arm := none) : Flow Unit := do
  expect s!"deliver {n}"
    (← step s!"deliver {n}" (.trusted (.finalizeOutcome i (unit n) arm value))) .done

/-- Settles the ready prefix of a study. -/
def settle (i : StudyId) : Flow Unit := do
  expect "settle" (← step "settle" (.trusted (.settlePrefix i))) .done

/-- The admissions of a study the emulator stores. -/
def admissions (i : StudyId) : Flow (List Admission) := do
  return (← get).db.rt.view.admissions i

/-- Submits verdicts and inspects: the inspection, on a snapshot that writes
no row and draws no ticket, replies as the submission did. -/
def evaluate (i : StudyId) (vs : List Verdict := []) : Flow (Evaluation × Option Receipt) := do
  let reply ← step "evaluate" (.actor (.submitVerdicts i vs))
  let .status key _ (some ev) receipt := reply | throw "evaluate: no evaluation"
  expect "evaluate: the study of the status" key i
  let before := (← get).db
  expect "inspect: the reply of the evaluation" (← step "inspect" (.actor (.inspect i))) reply
  let d := (← get).db
  expect "inspect: the rows of the store untouched" (storeRows d.rt.view)
    (storeRows before.rt.view)
  expect "inspect: the rows of the journal untouched" (tableRows d) (tableRows before)
  expect "inspect: no ticket drawn" d.drawn before.drawn
  return (ev, receipt)

/-- A funded study of a design from registration to its receipt: an outcome
is refused before the release of its unit and under the wrong arm, the first
outcome stands on a resend, the ready prefix settles, the rejection issues
the receipt of its evaluation, and a later evaluation of a longer prefix
refers to the same receipt. -/
def designFlow (design : Design) : Flow Unit := do
  let study := { spec with design, allocation :=
    if design == .assigned then some (.fixed (1 / 2)) else none }
  let i ← register study
  expect "the row of the study" ((← get).db.studies.map (·.value)) [(i, 0, false)]
  let e ← enroll i 0
  let arm : Option Arm :=
    match design with
    | .paired => some .candidate
    | .assigned => e.arm
    | _ => none
  refused "an outcome before the release" (.trusted (.finalizeOutcome i (unit 0) arm 2))
  release 0
  unchanged "a second release" (.trusted (.release (unit 0)))
  let expected ← match design with
    | .scored => do
      refused "an arm of a scored unit" (.trusted (.finalizeOutcome i (unit 0) (some .candidate) 2))
      deliver i 0 6
      unchanged "an outcome sent again" (.trusted (.finalizeOutcome i (unit 0) none 6))
      unchanged "another outcome of the unit" (.trusted (.finalizeOutcome i (unit 0) none (-2)))
      pure (Input.scored 1)
    | .paired => do
      refused "a paired outcome without an arm" (.trusted (.finalizeOutcome i (unit 0) none 2))
      deliver i 0 8 (some .candidate)
      unchanged "another candidate outcome"
        (.trusted (.finalizeOutcome i (unit 0) (some .candidate) 0))
      settle i
      expect "no admission before the baseline" (← admissions i) []
      deliver i 0 (-4) (some .baseline)
      pure (.paired 2)
    | .assigned => do
      expect "the arm of a low ticket" e.arm (some .candidate)
      refused "an assigned outcome without an arm" (.trusted (.finalizeOutcome i (unit 0) none 2))
      refused "an outcome of the other arm"
        (.trusted (.finalizeOutcome i (unit 0) (some .baseline) 2))
      deliver i 0 2 e.arm
      unchanged "another outcome of the arm" (.trusted (.finalizeOutcome i (unit 0) e.arm 0))
      pure (.assigned .candidate (1 / 2) 1)
    | .direct => do
      refused "a negative e-factor" (.trusted (.finalizeOutcome i (unit 0) none (-1)))
        (.runtime .negativeEFactor)
      deliver i 0 4
      unchanged "another e-factor of the unit" (.trusted (.finalizeOutcome i (unit 0) none 1))
      pure (.direct 2)
  settle i
  expect "the settled unit" (← admissions i) [⟨0, unit 0⟩]
  unchanged "a settlement with nothing ready" (.trusted (.settlePrefix i))
  let (ev, c) ← evaluate i
  expect "the decision" ev.decision .rejectNull
  expect "the evidence" ev.evidence 2
  expect "the receipt" c
    (some ⟨i, specificationDigest study, ev.id, 1, digest [expected], account⟩)
  expect "the charge" (← get).db.rt.view.errorBudgetCharges [⟨account, i, study.alpha⟩]
  let _ ← enroll i 1
  release 1
  expect "the accepted inputs at each allocation"
    (((ProtocolEmulator.tables (← get).db).allocations i).map fun a =>
      (a.1, a.2.sourceIdx, a.2.allocationPrefix))
    [(0, 0, 0), (1, 1, 1)]
  if design == .paired then
    deliver i 1 0 (some .baseline)
    deliver i 1 0 (some .candidate)
  else
    deliver i 1 0 (if design == .assigned then some .candidate else none)
  settle i
  let (later, again) ← evaluate i
  expect "the later prefix" later.prefixLength 2
  expect "the receipt of the terminal evaluation" again c

/-- What the protocol and the runtime refuse, and what a refusal leaves: a
registration the policy refuses draws nothing and one the runtime refuses
keeps its identity drawn; an enrollment needs the offer at its index, an
open intake and a study that is not paused; an enrollment the runtime
refuses keeps its ticket drawn; outcomes need a released, selected and
unexcluded unit; two studies share the source. -/
def policyFlow : Flow Unit := do
  refused "a registration without an account"
    (.actor (.register { spec with budgetAccount := none }))
  refused "a registration under another valuation"
    (.actor (.register { spec with scoreDigest := digest [] })) (.runtime .scoreDigestMismatch)
    (tickets := 3)
  refused "a registration under an unknown stake rule"
    (.actor (.register { spec with stakes := .predictable "missing" (digest []) }))
    (.runtime .stakeRuleMismatch) (tickets := 3)
  refused "a registration with a rule on the baseline"
    (.actor (.register { spec with exclusions := [⟨"late", .baselineOutcome⟩] }))
  refused "a registration on an unknown account"
    (.actor (.register { spec with budgetAccount := some ⟨"missing"⟩ })) (.runtime .unknownAccount)
    (tickets := 3)
  expect "the identities drawn by refused registrations" (← get).db.drawn 9
  for (name, move) in [("a pause", Move.actor (.pause ⟨"missing"⟩)),
      ("an inspection", .actor (.inspect ⟨"missing"⟩)),
      ("an outcome", .trusted (.finalizeOutcome ⟨"missing"⟩ (unit 0) none 2)),
      ("a settlement", .trusted (.settlePrefix ⟨"missing"⟩))] do
    refused s!"{name} of an unknown study" move (stored := .runtime .unknownStudy)
  offer 0
  let i ← register spec
  expect "the source cursor at registration" ((ProtocolEmulator.tables (← get).db).studies i)
    (some (1, false))
  refused "an enrollment before the source cursor" (.actor (.requestEnrollment i (unit 0) 0 plain))
  refused "an offer of an offered unit" (.trusted (.offer (unit 0) late))
  refused "an enrollment at an index not offered" (.actor (.requestEnrollment i (unit 1) 1 plain))
  offer 1
  refused "an enrollment with other data" (.actor (.requestEnrollment i (unit 1) 1 late))
  refused "an enrollment of another unit" (.actor (.requestEnrollment i (unit 2) 1 plain))
  let _ ← step "enroll 1" (.actor (.requestEnrollment i (unit 1) 1 plain))
  refused "an enrollment at an allocated index" (.actor (.requestEnrollment i (unit 1) 1 plain))
  refused "an outcome before the release" (.trusted (.finalizeOutcome i (unit 1) none 2))
  let _ ← enroll i 2 late
  for n in List.range 3 do release n
  refused "an outcome of an excluded unit" (.trusted (.finalizeOutcome i (unit 2) none 2))
  refused "an outcome of a unit not enrolled" (.trusted (.finalizeOutcome i (unit 0) none 2))
  expect "pause" (← step "pause" (.actor (.pause i))) .done
  expect "the pause flag" ((ProtocolEmulator.tables (← get).db).studies i) (some (1, true))
  offer 3
  refused "an enrollment while paused" (.actor (.requestEnrollment i (unit 3) 3 plain))
  deliver i 1 1
  settle i
  expect "a settlement while paused" (← admissions i) [⟨0, unit 1⟩]
  expect "continue" (← step "continue" (.actor (.continueStudy i))) .done
  expect "the pause flag cleared" ((ProtocolEmulator.tables (← get).db).studies i)
    (some (1, false))
  offer 4
  release 4
  let drawn := (← get).db.drawn
  refused "an enrollment after the release" (.actor (.requestEnrollment i (unit 4) 4 plain))
  expect "the tickets drawn before the refusal" ((← get).db.drawn, drawn) (14, 14)
  let _ ← step "enroll 3" (.actor (.requestEnrollment i (unit 3) 3 plain))
  release 3
  deliver i 3 0
  settle i
  expect "the admissions around the excluded unit" (← admissions i) [⟨0, unit 1⟩, ⟨1, unit 3⟩]
  let (ev, c) ← evaluate i
  expect "no decision yet" ev.decision .continue
  expect "no receipt without a rejection" c none
  let other ← register { spec with exclusions := [] }
  offer 5 late
  refused "an enrollment under a rule not registered"
    (.actor (.requestEnrollment other (unit 5) 5 late)) (.runtime (.unregisteredRule "late"))
    (tickets := 1)
  let _ ← enroll other 6
  let _ ← step "enroll 6 in the first study" (.actor (.requestEnrollment i (unit 6) 6 plain))
  release 6
  deliver other 6 2
  deliver i 6 2
  settle other
  settle i
  expect "the admissions of the second study" (← admissions other) [⟨0, unit 6⟩]
  expect "the admissions of the first study" (← admissions i)
    [⟨0, unit 1⟩, ⟨1, unit 3⟩, ⟨2, unit 6⟩]
  let (rejection, receipt) ← evaluate other
  expect "the rejection of the second study" rejection.decision .rejectNull
  expect "the account of its receipt" (receipt.map (·.account)) (some account)
  refused "a registration beyond the budget" (.actor (.register spec)) (.runtime .budgetExceeded)
    (tickets := 3)

/-- A settlement drains the whole ready prefix and stops at the first unit
that is not ready, whatever the order of the outcomes. -/
def gapFlow (reverse : Bool) : Flow Unit := do
  let i ← register { spec with design := .paired }
  let _ ← enroll i 0
  let _ ← enroll i 1 late
  let _ ← enroll i 2
  for n in List.range 3 do release n
  if reverse then
    deliver i 2 1 (some .candidate)
    deliver i 2 0 (some .baseline)
    deliver i 0 2 (some .candidate)
    settle i
    expect "no admission past a unit that is not ready" (← admissions i) []
    deliver i 0 0 (some .baseline)
  else
    deliver i 0 0 (some .baseline)
    deliver i 0 2 (some .candidate)
    settle i
    expect "the first unit alone" (← admissions i) [⟨0, unit 0⟩]
    deliver i 2 0 (some .baseline)
    deliver i 2 1 (some .candidate)
  settle i
  expect "the ready prefix" (← admissions i) [⟨0, unit 0⟩, ⟨1, unit 2⟩]
  let (ev, c) ← evaluate i
  expect "the prefix evaluated" ev.prefixLength 2
  expect "the prefix of the receipt" (c.map (·.prefixLength)) (some 2)

/-- A unit whose ticket is not below the selection ratio is enrolled and
never scored. The ticket is the fourth of the tape. -/
def selectionFlow : Flow Unit := do
  let i ← register { spec with selection := .ratio (1 / 2) }
  let e ← enroll i 0
  release 0
  expect "the ticket of the tape" e.ticket.value (2 ^ 52)
  expect "the unit is not selected" e.selected false
  refused "an outcome of a unit not selected" (.trusted (.finalizeOutcome i (unit 0) none 2))
  let _ ← enroll i 1
  release 1
  deliver i 1 2
  settle i
  expect "the admission of the selected unit" (← admissions i) [⟨0, unit 1⟩]

/-- A high ticket assigns the baseline arm, and the next propensity follows
the evidence. The ticket is the fourth of the tape. -/
def baselineFlow : Flow Unit := do
  let study := { spec with design := .assigned, allocation := some (.adaptive (1 / 10)) }
  let i ← register study
  let e ← enroll i 0
  release 0
  expect "the arm of a high ticket" e.arm (some .baseline)
  refused "an outcome of the other arm" (.trusted (.finalizeOutcome i (unit 0) (some .candidate) 2))
  deliver i 0 (-2) e.arm
  settle i
  let (ev, _) ← evaluate i
  expect "the input of the baseline arm" ev.prefixDigest (digest [.assigned .baseline (1 / 2) (-1)])
  expect "the rejection" ev.decision .rejectNull
  let next ← enroll i 1
  expect "the adaptive propensity" next.propensity (some (propensity study ev.evidence))

/-- A registered condition decides between a veto and exhaustion; neither
issues a receipt. -/
def conditionFlow (veto : Bool) : Flow Unit := do
  let i ← register { spec with maxAdmitted := 1, conditions := [⟨"gate", "required"⟩] }
  let _ ← enroll i 0
  release 0
  deliver i 0 (if veto then 2 else 0)
  settle i
  let (ev, c) ← evaluate i [⟨"gate", !veto, digest []⟩]
  expect "no receipt" c none
  expect "the terminal decision" ev.decision (if veto then .vetoed ["gate"] else .exhausted)

/-- A study under the host's predictable stake rule rejects with a receipt. -/
def predictableFlow : Flow Unit := do
  let i ← register { spec with stakes := .predictable "all-in" ruleDigest }
  let _ ← enroll i 0
  release 0
  deliver i 0 2
  settle i
  let (ev, c) ← evaluate i
  expect "the wealth of the rule" ev.components [2]
  expect "the receipt" c.isSome true

/-- The rows the run-checkable predicates read, from the emulator. -/
def audit (d : State codec) : Option (Audit Rat) :=
  match (ProtocolEmulator.run (loadRowsWith session codec) d).1 with
  | .ok rows =>
    let st := d.rt.view
    let enrolled := st.enrollmentRows.filter fun x => rows.studies.any fun s => s.1 == x.1
    some
      { toRows := rows
        enrollments :=
          Emulator.ordered
            (fun a b => decide (a.1.value < b.1.value) || (a.1 == b.1 && decide (a.2.1 < b.2.1)))
            (enrolled.map fun x => (x.1, x.2.ordinal, x.2.unit))
        stored := st.studies.map (·.id) }
  | .error _ => none

/-- Runs a history on both runners from a tape and records its first
failure, or the predicates the journal it leaves fails. -/
def scenario (name : String) (raw : Nat → Ticket) (flow : Flow Unit) : Check Unit :=
  match World.initial raw with
  | none => check s!"{name}: the initial state" false
  | some w =>
    match flow.run w with
    | .error e => modify (·.push s!"{name}: {e}")
    | .ok ((), w) =>
      match audit w.db with
      | none => check s!"{name}: the rows of the journal load" false
      | some a =>
        unless (ProtocolReport.ofAudit a).all do
          modify (·.push s!"{name}: the journal fails {repr (ProtocolReport.ofAudit a)}")

/-- The moves of the protocol over the emulator as in memory. -/
def moveTests : Check Unit := do
  for (name, design) in [("scored", Design.scored), ("paired", .paired), ("assigned", .assigned),
      ("direct", .direct)] do
    scenario s!"a {name} study" (tape id) (designFlow design)
  scenario "refusals" (tape id) policyFlow
  scenario "a gap in the prefix" (tape id) (gapFlow false)
  scenario "a gap in the prefix, outcomes in reverse" (tape id) (gapFlow true)
  scenario "selection" (tapeWith 3 (2 ^ 52)) selectionFlow
  scenario "the baseline arm" (tapeWith 3 (2 ^ 53 - 1)) baselineFlow
  scenario "a veto" (tape id) (conditionFlow true)
  scenario "exhaustion" (tape id) (conditionFlow false)
  scenario "a predictable stake rule" (tape id) predictableFlow

/-! ### Committed moves are protocol steps

The emulator meets the contract of the protocol over the store
(`ProtocolEmulator.contract`), so the run of a move on a state with the
invariant is rolled back or is a protocol step, and a receipt it replies
with is valid in the store it leaves. -/

/-- The protocol state a state of the emulator holds. -/
abbrev held (d : State codec) :=
  stateOf ProtocolEmulator.storage backend authority ProtocolEmulator.tables d

example {move : Move Rat} {d : State codec} (hinv : (held d).Invariant authority) :
    (held (ProtocolEmulator.run (runMoveWith backend authority codec move) d).2 = held d ∧
        ∀ reply, (ProtocolEmulator.run (runMoveWith backend authority codec move) d).1 ≠
          .ok reply) ∨
      ∃ reply,
        ProtocolStep authority (held d) move reply
          (held (ProtocolEmulator.run (runMoveWith backend authority codec move) d).2) ∧
        ∀ b, (ProtocolEmulator.run (runMoveWith backend authority codec move) d).1 = .ok b →
          b = reply :=
  (ProtocolEmulator.contract codec).runMove_sound hinv (ProtocolEmulator.run_runs _ d)

example {move : Move Rat} {d : State codec} {id : StudyId} {status : Status}
    {ev : Option Evaluation} {c : Receipt} (hinv : (held d).Invariant authority)
    (ok : (ProtocolEmulator.run (runMoveWith backend authority codec move) d).1 =
      .ok (.status id status ev (some c))) :
    c.Valid authority
      (ProtocolEmulator.run (runMoveWith backend authority codec move) d).2.rt.view id := by
  have C := ProtocolEmulator.contract codec
  rcases C.runMove_sound hinv (ProtocolEmulator.run_runs _ d) with ⟨_, none⟩ | ⟨reply, run, same⟩
  · exact absurd ok (none _)
  · cases same _ ok
    exact (run.receipt_sound (C.toSqlContract.sessionSound authority.host) hinv).2.2

/-- Every test of the file. -/
def tests : Check Unit := do
  outcomeTests
  dataTests
  rowTests
  orderTests
  keyTests
  transactionTests
  moveTests

end ProtocolStoreTest

def main : IO UInt32 := do
  let ((), failures) ← ProtocolStoreTest.tests.run #[]
  if failures.isEmpty then
    IO.println "protocol store tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
