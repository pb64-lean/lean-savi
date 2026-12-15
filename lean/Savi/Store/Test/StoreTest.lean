import Savi.Store.Basic
import Savi.Store.Decimal
import Savi.Store.Hex
import Savi.Store.Codec
import Savi.Store.Json
import Savi.Store.Load
import Savi.Store.Write
import Savi.Store.Postgres
import Savi.Store.Check
import Test.Scripts

/-!
Tests of the store layer that need no database, on exact rationals: the
codecs on the values the runtime writes and on the stripped forms PostgreSQL
returns, the decimal and hexadecimal text, the JSON encoding of every fixture
specification through its text form, including the key order and whitespace
that `jsonb` yields, the rejection of malformed text, the reconstruction of
decisions from labels and verdicts, the rows a transition appends, and the
report of a store. Every failure is printed and the process exits nonzero.
-/

open Savi Savi.Store

/-- Runs checks while accumulating the names of the failed ones. -/
abbrev Check := StateT (Array String) IO

/-- Records `name` as failed unless `ok`. -/
def check (name : String) (ok : Bool) : Check Unit :=
  unless ok do modify (·.push name)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  unless actual == expected do
    modify (·.push s!"{name}: expected {repr expected}, got {repr actual}")

/-- `n` copies of a character. -/
def repeated (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- A numeric value from its text, or the zero value when the text does not
parse, which no test text does. -/
def numeric (s : String) : Pg.PgNumeric :=
  match Pg.PgNumeric.fromString s with
  | .ok n => n
  | .error _ => {}

/-- The codecs of numbers: base-10000 groups, the numeric values the encoder
builds, the stripped forms PostgreSQL returns, and the rational pairs. -/
def numericTests : Check Unit := do
  checkEq "groups: zero" (Codec.groups 0) []
  checkEq "groups: one group" ((Codec.groups 9999).map (·.toNat)) [9999]
  checkEq "groups: two groups" ((Codec.groups 12345678).map (·.toNat)) [1234, 5678]
  checkEq "groups: value" (Codec.natOfGroups (Codec.groups 100010000)) 100010000
  checkEq "numeric: text of a natural" (toString (Codec.numericOfNat 12345678)) "12345678"
  checkEq "numeric: text of zero" (toString (Codec.numericOfNat 0)) "0"
  checkEq "numeric: text of a negative integer" (toString (Codec.numericOfInt (-42))) "-42"
  checkEq "numeric: text of ten thousand" (toString (Codec.numericOfNat 10000)) "10000"
  checkEq "numeric: parsed text reads back" (Codec.intOfNumeric (numeric "12345678"))
    (some 12345678)
  checkEq "numeric: stripped trailing groups" (Codec.intOfNumeric (numeric "10000")) (some 10000)
  checkEq "numeric: stripped form by fields" (Codec.intOfNumeric ⟨false, #[1], 1, 0, none⟩)
    (some 10000)
  checkEq "numeric: negative" (Codec.intOfNumeric (numeric "-3")) (some (-3))
  checkEq "numeric: zero" (Codec.intOfNumeric (numeric "0")) (some 0)
  checkEq "numeric: display scale without a fraction" (Codec.intOfNumeric (numeric "3.0")) (some 3)
  checkEq "numeric: a fraction is not an integer" (Codec.intOfNumeric (numeric "3.5")) none
  checkEq "numeric: a special value is not an integer" (Codec.intOfNumeric (numeric "NaN")) none
  checkEq "numeric: a small fraction is not an integer" (Codec.intOfNumeric (numeric "0.0001")) none
  checkEq "numeric: round trip of the encoder's text"
    (Codec.intOfNumeric (numeric (toString (Codec.numericOfInt (-9007199254740992)))))
    (some (-9007199254740992))
  checkEq "rational: pair of a rational"
    (Codec.ratOfPair (Codec.ratToPair (-3 / 7)).1 (Codec.ratToPair (-3 / 7)).2) (some (-3 / 7))
  checkEq "rational: pair from text" (Codec.ratOfPair (numeric "-3") (numeric "7")) (some (-3 / 7))
  checkEq "rational: unreduced pair" (Codec.ratOfPair (numeric "6") (numeric "14")) (some (3 / 7))
  checkEq "rational: zero denominator" (Codec.ratOfPair (numeric "1") (numeric "0")) none
  checkEq "rational: negative denominator" (Codec.ratOfPair (numeric "1") (numeric "-2")) none
  checkEq "rational: fractional numerator" (Codec.ratOfPair (numeric "1.5") (numeric "2")) none
  checkEq "rational: the propensity of the assigned fixture"
    (Codec.ratOfPair (Codec.ratToPair (6004799503160661 / 9007199254740992)).1
      (Codec.ratToPair (6004799503160661 / 9007199254740992)).2)
    (some (6004799503160661 / 9007199254740992))
  let firstOversized := 10000 ^ Codec.maxNumericGroups
  let withinLimit := Codec.numericOfNat (firstOversized - 1)
  checkEq "numeric: largest integer weight" withinLimit.weight 32767
  checkEq "numeric: largest wire text" (toString withinLimit).length 131072
  check "numeric: 32768 groups fit" (checkNumericPair "scores" "value" withinLimit withinLimit).isOk
  let eval : Evaluation := ⟨⟨"e"⟩, 0, Scripts.digest0, [], -(firstOversized : Rat), [],
    .continue, Scripts.digest0⟩
  check "numeric: oversized evidence identifies its column"
    (match evaluationParams ⟨"s"⟩ eval with
     | .error (.corrupt "evaluations" "evidence_numerator" _) => true
     | _ => false)
  check "numeric: oversized wealth denominator identifies its column"
    (match componentParams eval 0 (mkRat 1 firstOversized) with
     | .error (.corrupt "evaluation_components" "wealth_denominator" _) => true
     | _ => false)
  checkEq "int64: round trip" (Codec.natOfInt64? (Int64.ofNat 9007199254740991))
    (some 9007199254740991)
  checkEq "int64: negative" (Codec.natOfInt64? (-1 : Int64)) none
  checkEq "int64: beyond the range" (Codec.int64OfNat? (2 ^ 63)) none
  checkEq "int32: round trip" (Codec.natOfInt32? (Int32.ofNat 7)) (some 7)
  checkEq "int32: negative" (Codec.natOfInt32? (-1 : Int32)) none
  checkEq "ticket: round trip" (Ticket.ofInt64? (Ticket.toInt64 ⟨2 ^ 53 - 1, by decide⟩))
    (some ⟨2 ^ 53 - 1, by decide⟩)
  checkEq "ticket: beyond the space" (Ticket.ofInt64? (Int64.ofNat (2 ^ 53))) none
  checkEq "ticket: negative" (Ticket.ofInt64? (-1 : Int64)) none

/-- The decimal and hexadecimal text. -/
def textTests : Check Unit := do
  checkEq "decimal: negative" (Decimal.string (-120)) "-120"
  checkEq "decimal: zero" (Decimal.string 0) "0"
  checkEq "decimal: parse negative" (Decimal.parse? "-120") (some (-120))
  checkEq "decimal: parse positive" (Decimal.parse? "120") (some 120)
  checkEq "decimal: sign alone" (Decimal.parse? "-") none
  checkEq "decimal: empty" (Decimal.parse? "") none
  checkEq "decimal: letters" (Decimal.parse? "12a") none
  checkEq "decimal: natural refuses a sign" (Decimal.nat? "-1".toList) none
  let hex := "a6685f3b62d57bfc4935263140bae87fcd48088975c238c1c8455fa2c716659d"
  checkEq "hex: digest of the empty prefix" (digest []).toHexString hex
  checkEq "hex: agrees with the runtime's" (digest []).toHexString (digest []).toHex
  checkEq "hex: round trip" (Digest.ofHexString? hex) (some (digest []))
  checkEq "hex: uppercase" (Digest.ofHexString? hex.toUpper) (some (digest []))
  checkEq "hex: odd length" (Digest.ofHexString? "abc") none
  checkEq "hex: not a digit" (Digest.ofHexString? (repeated 64 'g')) none
  checkEq "hex: wrong length" (Digest.ofHexString? "00") none
  checkEq "hex: bytes" (Hex.encode [0, 15, 16, 255]) "000f10ff".toList
  checkEq "hex: decode bytes" (Hex.decode "000F10ff".toList) (some [0, 15, 16, 255])

/-- The JSON encoding: every fixture specification through the text form,
the layout the shipped queries read, the key order and whitespace of
`jsonb`, and malformed text. -/
def jsonTests : Check Unit := do
  for s in Scripts.specs do
    checkEq s!"json: text round trip of {repr s.design}" (Json.specOfText? (Json.specToText s)).toOption
      (some s)
  checkEq "json: layout" (Json.specToText Scripts.assignedSpec)
    ("{\"allocation\":{\"adaptive\":{\"den\":\"10\",\"num\":\"1\"}},\"alpha\":{\"den\":\"2\",\"num\":\"1\"}," ++
     "\"bound\":{\"den\":\"1\",\"num\":\"2\"},\"budgetAccount\":null," ++
     "\"conditions\":[{\"name\":\"c1\",\"statement\":\"the first condition\"}]," ++
     "\"design\":\"assigned\"," ++
     "\"exclusions\":[{\"name\":\"late\",\"scope\":\"enrollment\"}," ++
     "{\"name\":\"negative\",\"scope\":\"baselineOutcome\"}]," ++
     "\"margin\":{\"den\":\"1\",\"num\":\"0\"},\"maxAdmitted\":3,\"minAdmitted\":2," ++
     "\"scoreDigest\":\"" ++ repeated 64 '0' ++ "\"," ++
     "\"selection\":\"all\",\"stakes\":{\"constantGrid\":[0]}}")
  let reordered := "{ \"design\" : \"scored\", \"stakes\": {\"constantGrid\": [0, 1]},\n" ++
    "\"selection\": {\"ratio\": {\"num\": \"1\", \"den\": \"2\"}}, \"bound\": {\"num\": \"2\", \"den\": \"1\"}," ++
    "\"margin\": {\"num\": \"0\", \"den\": \"1\"}, \"alpha\": {\"num\": \"1\", \"den\": \"2\"}," ++
    "\"minAdmitted\": 2, \"maxAdmitted\": 3, \"allocation\": null," ++
    "\"exclusions\": [{\"name\": \"late\", \"scope\": \"enrollment\"}," ++
    "{\"name\": \"negative\", \"scope\": \"baselineOutcome\"}]," ++
    "\"conditions\": [{\"name\": \"c1\", \"statement\": \"the first condition\"}]," ++
    "\"scoreDigest\": \"" ++ repeated 64 '0' ++ "\", \"budgetAccount\": null }"
  checkEq "json: reordered keys and whitespace" (Json.specOfText? reordered).toOption
    (some Scripts.ratioSpec)
  let predictable := Json.specToText Scripts.predictableSpec
  check "json: predictable policy carries its digest"
    ((predictable.splitOn (String.join (List.replicate 32 "01"))).length == 2)
  checkEq "json: budget account" (Json.specOfText? (Json.specToText Scripts.budgetSpec)).toOption
    (some Scripts.budgetSpec)
  check "json: negative denominator refused"
    ((Json.decodeRat (Lean.Json.mkObj [("num", .str "1"), ("den", .str "-2")])).toOption.isNone)
  check "json: zero denominator refused"
    ((Json.decodeRat (Lean.Json.mkObj [("num", .str "1"), ("den", .str "0")])).toOption.isNone)
  check "json: non-hex digest refused"
    ((Json.decodeDigest (.str (repeated 64 'z'))).toOption.isNone)
  let ambiguous := Lean.Json.mkObj [("fixed", Json.encodeRat (1 / 2)), ("adaptive", Json.encodeRat (1 / 4))]
  check "json: ambiguous allocation refused" (Json.decodeAllocation ambiguous).toOption.isNone
  let both := (Json.encodeStakePolicy Scripts.predictableSpec.stakes).setObjVal!
    "constantGrid" (Json.encodeList Json.encodeNat [0, 1])
  let spec := (Json.encodeStudySpec Scripts.scoredSpec).setObjVal! "stakes" both
  check "json: ambiguous stake policy refused by the loader"
    (match specificationOf spec.compress with
     | .error (.corrupt "studies" "specification" _) => true
     | _ => false)
  check "json: missing stake policy tag refused"
    (Json.decodeStakePolicy (Lean.Json.mkObj [])).toOption.isNone
  check "json: missing field refused"
    ((Json.specOfText? "{\"design\": \"scored\"}").toOption.isNone)
  check "json: unknown design refused" ((Json.decodeDesign (.str "other")).toOption.isNone)
  check "json: fractional natural refused" ((Json.decodeNat (.num ⟨15, 1⟩)).toOption.isNone)
  check "json: not json refused" ((Json.specOfText? "{").toOption.isNone)

/-- The enumerated columns and the decision reconstruction. -/
def enumTests : Check Unit := do
  checkEq "arm: baseline" (Arm.ofDb (Arm.toDb .baseline)) .baseline
  checkEq "status: terminal label" (Status.toDb .terminal).toLabel "terminal"
  checkEq "decision: reject_null label" (Decision.toLabel .rejectNull).toLabel "reject_null"
  checkEq "decision: vetoed from verdicts"
    (Decision.ofLabel .vetoed (failingOf [⟨"c1", false, Scripts.digest0⟩, ⟨"c2", true, Scripts.digest0⟩]))
    (.vetoed ["c1"])
  checkEq "decision: continue ignores failing names" (Decision.ofLabel .continue ["c1"]) .continue
  checkEq "decision: failing of exhausted" (Decision.failing .exhausted) []

/-- The rows a transition appends. -/
def appendedTests : Check Unit := do
  let id : StudyId := ⟨"study"⟩
  match Store.register Scripts.host id Scripts.scoredSpec (Store.initial []) with
  | .error e => check s!"appended: registration failed with {repr e}" false
  | .ok st =>
    checkEq "appended: registration" (appended (Store.initial []) st).studies
      [Study.registered id Scripts.scoredSpec]
    checkEq "appended: nothing else at registration" (appended (Store.initial []) st).enrollments []
    checkEq "appended: self" (appended st st) ⟨[], [], [], [], [], [], [], []⟩
    match Store.enroll Scripts.host id (Scripts.unit "u1") Scripts.late ⟨0, by decide⟩ st with
    | .error e => check s!"appended: enrollment failed with {repr e}" false
    | .ok (e, st') =>
      checkEq "appended: enrollment" (appended st st').enrollments [(id, e)]
      checkEq "appended: exclusion at enrollment" (appended st st').exclusions
        [(id, ⟨Scripts.unit "u1", "late"⟩)]
      checkEq "appended: no terminal mark" (appended st st').terminal []
    let terminal := st.markTerminal id ⟨"e"⟩
    checkEq "appended: terminal mark" (appended st terminal).terminal [(id, ⟨"e"⟩)]
    checkEq "appended: terminal mark once" (appended terminal terminal).terminal []

/-- The report of a store. -/
def reportTests : Check Unit := do
  let id : StudyId := ⟨"study"⟩
  match Store.register Scripts.host id Scripts.scoredSpec (Store.initial []) with
  | .error e => check s!"report: registration failed with {repr e}" false
  | .ok st =>
    let study := Study.registered id Scripts.scoredSpec
    check "report: fresh study passes" (Report.ofStore st study).all
    let corrupt := { st with admissionRows := [(id, ⟨5, Scripts.unit "u1"⟩)] }
    check "report: admission at position 5 fails density" !(Report.ofStore corrupt study).admissionsDense
    check "report: admission at position 5 fails completeness"
      !(Report.ofStore corrupt study).inputsComplete
    check "report: not all" !(Report.ofStore corrupt study).all

def tests : Check Unit := do
  numericTests
  textTests
  jsonTests
  enumTests
  appendedTests
  reportTests

def main : IO UInt32 := do
  let ((), failures) ← tests.run #[]
  if failures.isEmpty then
    IO.println "store tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
