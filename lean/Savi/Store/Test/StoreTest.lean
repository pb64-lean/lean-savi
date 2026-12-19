import Savi.Store.Basic
import Savi.Store.Decimal
import Savi.Store.Hex
import Savi.Store.Codec
import Savi.Store.Json
import Savi.Store.Load
import Savi.Store.Write
import Savi.Store.Frame
import Savi.Store.Postgres
import Savi.Store.RoundTrip
import Savi.Store.Storage
import Savi.Store.SqlSoundness
import Savi.Store.Check
import Test.Scripts
import Test.SqlEmulator

/-!
Tests of the store layer that need no database, on exact rationals: the
codecs on the values the runtime writes and on the stripped forms PostgreSQL
returns, the decimal and hexadecimal text, the JSON encoding of every fixture
specification through its text form, including the key order and whitespace
that `jsonb` yields, the string escapes and Unicode of JSON text, the
rejection of malformed text, the reconstruction of decisions from labels and
verdicts, the rows a transition appends, the report of a store, a model
of the PostgreSQL runtime that meets `Storage.Transactional` and runs the
fixtures' studies as the in-memory runtime does, and a relational emulator
of the checked queries, its selects sorted as the queries order their rows,
that meets `SqlContract` and runs the same studies through the runtime the
PostgreSQL runtime runs. Every failure is printed and the process exits
nonzero.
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
which is the compact text of its encoding, the layout the shipped queries
read, the key order and whitespace of `jsonb`, the string escapes and
Unicode the text parser reads and the printer writes, and malformed text. -/
def jsonTests : Check Unit := do
  for s in Scripts.specs do
    checkEq s!"json: text round trip of {repr s.design}" (Json.specOfText? (Json.specToText s)).toOption
      (some s)
    let study := Study.registered ⟨"study"⟩ s
    let p := studyParams study
    let row : SaviDb.Queries.SelectStudy.Row :=
      ⟨⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, .active, none⟩,
        (SaviDb.Queries.SelectStudy.specializedPred_iff_validPred _).mp trivial⟩
    checkEq s!"json: registered row of {repr s.design}" (studyOfRow row).toOption (some study)
    checkEq s!"json: compact text of {repr s.design}" (Json.specToText s)
      (Json.encodeStudySpec s).compress
    check s!"json: parsed value of {repr s.design}"
      ((JsonText.parse (Json.specToText s)).toOption.map (·.toJson) == some (Json.encodeStudySpec s))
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
  check "json: reordered keys and whitespace parse as Lean.Json.parse reads them"
    ((JsonText.parse reordered).toOption.map (·.toJson) == (Lean.Json.parse reordered).toOption)
  let jsonb := "{\"alpha\": {\"den\": \"2\", \"num\": \"1\"}, \"bound\": {\"den\": \"1\", \"num\": \"2\"}, " ++
    "\"design\": \"assigned\", \"margin\": {\"den\": \"1\", \"num\": \"0\"}, " ++
    "\"stakes\": {\"constantGrid\": [0]}, \"selection\": \"all\", " ++
    "\"allocation\": {\"adaptive\": {\"den\": \"10\", \"num\": \"1\"}}, " ++
    "\"conditions\": [{\"name\": \"c1\", \"statement\": \"the first condition\"}], " ++
    "\"exclusions\": [{\"name\": \"late\", \"scope\": \"enrollment\"}, " ++
    "{\"name\": \"negative\", \"scope\": \"baselineOutcome\"}], " ++
    "\"maxAdmitted\": 3, \"minAdmitted\": 2, \"scoreDigest\": \"" ++ repeated 64 '0' ++ "\", " ++
    "\"budgetAccount\": null}"
  checkEq "json: text as jsonb prints it" (Json.specOfText? jsonb).toOption (some Scripts.assignedSpec)
  let unicode : StudySpec := { Scripts.assignedSpec with
    conditions := [⟨"c\"1\\", "λ → \"quoted\"\n\ttab\r 😀 \x01 é/"⟩]
    budgetAccount := some ⟨"budget \"é\" 😀"⟩ }
  checkEq "json: escapes and Unicode round trip" (Json.specOfText? (Json.specToText unicode)).toOption
    (some unicode)
  checkEq "json: escapes and Unicode in the compact text" (Json.specToText unicode)
    (Json.encodeStudySpec unicode).compress
  let unicodeStudy := Study.registered ⟨"study"⟩ unicode
  let unicodeParams := studyParams unicodeStudy
  let unicodeRow : SaviDb.Queries.SelectStudy.Row :=
    ⟨⟨unicodeParams.id, unicodeParams.specification, unicodeParams.specificationDigest,
        unicodeParams.scoreDigest, .active, none⟩,
      (SaviDb.Queries.SelectStudy.specializedPred_iff_validPred _).mp trivial⟩
  checkEq "json: registered row with escapes and Unicode" (studyOfRow unicodeRow).toOption
    (some unicodeStudy)
  let assigned := Json.specToText Scripts.assignedSpec
  check "json: fraction refused"
    ((Json.specOfText? (assigned.replace "\"maxAdmitted\":3" "\"maxAdmitted\":3.0")).toOption.isNone)
  check "json: exponent refused"
    ((Json.specOfText? (assigned.replace "\"maxAdmitted\":3" "\"maxAdmitted\":3e0")).toOption.isNone)
  check "json: negative natural refused"
    ((Json.specOfText? (assigned.replace "\"maxAdmitted\":3" "\"maxAdmitted\":-3")).toOption.isNone)
  check "json: text after the object refused" ((Json.specOfText? (assigned ++ "}")).toOption.isNone)
  check "json: empty text refused" ((Json.specOfText? "").toOption.isNone)
  let stringOf (t : String) : Option String :=
    match JsonText.parse t with
    | .ok (.str s) => some s
    | _ => none
  let compact (t : String) : Option String := (JsonText.parse t).toOption.map JsonText.render
  checkEq "json text: one-letter escapes" (stringOf "\"a\\\"b\\\\c\\/d\\be\\ff\\ng\\rh\\ti\"")
    (some "a\"b\\c/d\x08e\x0cf\ng\rh\ti")
  checkEq "json text: \\u escapes of either case"
    (stringOf "\"\\u0041\\u00e9\\u00E9\\u20AC\\u001f\"") (some "Aéé€\x1f")
  checkEq "json text: surrogate pairs" (stringOf "\"\\ud83d\\ude00\\uD83D\\uDE00\"") (some "😀😀")
  checkEq "json text: unescaped Unicode" (stringOf "\"é€😀\x7f\"") (some "é€😀\x7f")
  let awkward := "a\"b\\c/d\x08e\x0cf\ng\rh\ti\x00j\x1fk\x7fé€😀"
  checkEq "json text: printed escapes" (JsonText.render (.str awkward))
    "\"a\\\"b\\\\c/d\\u0008e\\u000cf\\ng\\rh\\u0009i\\u0000j\\u001fk\x7fé€😀\""
  checkEq "json text: printed as Lean.Json.compress prints" (JsonText.render (.str awkward))
    (Lean.Json.str awkward).compress
  checkEq "json text: string round trip" (stringOf (JsonText.render (.str awkward))) (some awkward)
  checkEq "json text: whitespace"
    (compact " \t\r\n[ 1 ,\t-2 ,\r\n{ \"b\" : null , \"a\" : [ ] } , true,false ] \n")
    (some "[1,-2,{\"b\":null,\"a\":[]},true,false]")
  checkEq "json text: integers" (compact "[0,-0,7,-12345678901234567890]")
    (some "[0,0,7,-12345678901234567890]")
  checkEq "json text: nesting" (compact "[[[{\"a\":{\"b\":[{}]}}]]]")
    (some "[[[{\"a\":{\"b\":[{}]}}]]]")
  checkEq "json text: members sorted in a Lean.Json"
    ((JsonText.parse "{\"b\":1,\"a\":[true,null,\"x\"]}").toOption.map (·.toJson.compress))
    (some "{\"a\":[true,null,\"x\"],\"b\":1}")
  for t in ["", " ", "1.5", "1e2", "1E2", "+1", "-", "01", "-01", "--1", "1-2", "[1,]", "[1 2]", "[",
      "[1", "]", "[1]]", "{\"a\":1,}", "{\"a\" 1}", "{\"a\":}", "{a:1}", "{1:2}", "{", "{}{}", "\"abc",
      "\"abc\\", "\"\\x\"", "\"\\u12g4\"", "\"\\u12\"", "\"\\ud83d\"", "\"\\ud83dx\"",
      "\"\\ud83d\\u0041\"", "\"\\ude00\"", "\"a\nb\"", "\"a\tb\"", "null x", "nul", "tru", "falsy",
      "1 2", "'a'"] do
    check s!"json text: {repr t} refused" (JsonText.parse t).toOption.isNone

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

  let t : Evaluation := ⟨⟨"terminal"⟩, 2, Scripts.digest0, [], 2, Scripts.mixedVerdicts,
    .vetoed ["a2", "a-2"], Scripts.digest0⟩
  let s := { Study.registered ⟨"study"⟩ Scripts.conditionsSpec with
    status := .terminal, terminalEvaluation := some t.id }
  let st := { Store.initial [] with studies := [s], evaluationRows := [(s.id, t)] }
  let later := { t with
    id := ⟨"later"⟩, prefixLength := 3,
    verdicts := Scripts.sortedVerdicts.map fun v => { v with holds := true } }
  let loaded : Option Evaluation := do
    let p ← (evaluationParams s.id later).toOption
    let row ← (SaviDb.Queries.SelectEvaluations.validate (evaluationData p)).toOption
    let failing ← (terminalFailingOf s.terminalEvaluation (terminalVerdictRows st s)).toOption
    let rows := later.verdicts.map fun v => verdictRow (verdictParams later v)
    (evaluationOfRows s.terminalEvaluation failing row [] rows).toOption
  checkEq "decision: repeated veto uses the terminal failures in query order" loaded
    (some { later with decision := .vetoed ["a-2", "a2"] })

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

/-- Admission order is a separate obligation even with dense admission positions. -/
def orderTests : Check Unit := do
  let id : StudyId := ⟨"study"⟩
  let u := Scripts.unit "0"
  let v := Scripts.unit "1"
  let first : Enrollment := ⟨0, u, ⟨0, by decide⟩, true, none, none⟩
  let second := { first with ordinal := 1, unit := v }
  let st := { Store.initial [] with enrollmentRows := [(id, first), (id, second)] }
  let rows := fun (xs : List Admission) => { st with admissionRows := xs.map (id, ·) }
  check "order: empty" (admissionsOrdered st id)
  check "order: prefix" (admissionsOrdered (rows [⟨0, u⟩]) id)
  check "order: complete" (admissionsOrdered (rows [⟨0, u⟩, ⟨1, v⟩]) id)
  check "order: reversed rows" !(admissionsOrdered (rows [⟨1, v⟩, ⟨0, u⟩]) id)
  check "order: position gap" !(admissionsOrdered (rows [⟨1, u⟩]) id)
  let skipped := rows [⟨0, v⟩]
  check "order: skipped" !(admissionsOrdered skipped id)
  check "order: excluded" (admissionsOrdered { skipped with exclusionRows := [(id, ⟨u, "late"⟩)] } id)
  check "order: unselected" (admissionsOrdered
    { skipped with enrollmentRows := [(id, { first with selected := false }), (id, second)] } id)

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
  match Store.register Scripts.host id Scripts.budgetSpec (Store.initial Scripts.budgets) with
  | .error e => check s!"report: charged registration failed with {repr e}" false
  | .ok st =>
    let study := Study.registered id Scripts.budgetSpec
    check "report: charged study passes" (Report.ofStore st study).all
    let wrongAlpha := st.errorBudgetCharges.map fun c => { c with alpha := 1 / 21 }
    let wrongAccount := st.errorBudgetCharges.map fun c => { c with account := ⟨"other"⟩ }
    for (name, charges) in
        [("missing charge", []), ("wrong alpha", wrongAlpha), ("wrong account", wrongAccount)] do
      let corrupt := { st with errorBudgetCharges := charges }
      check s!"report: {name} fails charge completeness" !(chargesComplete corrupt study)
      let report := Report.ofStore corrupt study
      check s!"report: {name} reported" !report.chargesComplete
      check s!"report: {name} fails the report" !report.all

/-! ### A model of the PostgreSQL runtime

The database is a store value. Each operation loads the rows the PostgreSQL
runtime loads, runs the transition on them and commits the rows it appended,
so `Storage.Transactional`, of which `Postgres.Faithful` is an instance, holds
of a runtime whose operations succeed.
-/

/-- The model's database: the store and the number of tickets drawn. -/
structure Db where
  /-- The store. -/
  store : Store
  /-- The number of tickets drawn. -/
  drawn : Nat

/-- The ticket `k` draws after those drawn. -/
def Db.ticket (db : Db) (k : Nat) : Ticket := ⟨(db.drawn + k) % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

/-- The identity of the next three tickets. -/
def Db.identity (db : Db) : String := uuidOfTickets (db.ticket 0) (db.ticket 1) (db.ticket 2)

/-- The database after `n` draws. -/
def Db.draw (db : Db) (n : Nat) : Db := { db with drawn := db.drawn + n }

/-- A program of the model: its result and the database after it. -/
def Model (Outcome α : Type) : Type := Host Outcome → Db → Except Store.Error α × Db

instance {Outcome : Type} : Monad (Model Outcome) where
  pure a := fun _ db => (.ok a, db)
  bind x k := fun host db =>
    match x host db with
    | (.ok a, db') => k a host db'
    | (.error e, db') => (.error e, db')

/-- What a transaction loads of a study. -/
def studyLoad (st : Store) (id : StudyId) : Option Store :=
  (st.study id).map fun s => studyRows st s (st.studyScores s.id) (st.exclusions s.id)

/-- What a registration loads of an account. -/
def accountLoad (st : Store) : Option AccountId → Store
  | none => Store.initial []
  | some a =>
    match st.budget a with
    | none => Store.initial []
    | some b =>
      { Store.initial [b] with
        errorBudgetCharges :=
          st.errorBudgetCharges.filter fun c => Decidable.decide (c.account = a) }

/-- The store after a commit of the rows appended from `p` to `p'`, unless an identity they
add is taken. -/
def commit (st p p' : Store) : Option Store :=
  if (∀ s ∈ (appended p p').studies, st.study s.id = none) ∧
      ∀ x ∈ (appended p p').evaluations, st.evaluation x.2.id = none then
    some ((appended p p').apply st)
  else none

/-- A writing transaction: loads, runs the transition on the load and commits what it
appended. -/
def transact {α : Type} (load : Store → Option Store)
    (f : Store → Except Savi.Error (α × Store)) (db : Db) : Except Store.Error α × Db :=
  match load db.store with
  | none => (.error (.refused .unknownStudy), db)
  | some p =>
    match f p with
    | .error e => (.error (.refused e), db)
    | .ok (a, p') =>
      match commit db.store p p' with
      | none => (.error (.writeRefused "commit"), db)
      | some st' => (.ok a, { db with store := st' })

/-- A read-only transaction on a load of the study. -/
def snapshot {α : Type} (id : StudyId) (f : Store → Except Savi.Error α) (db : Db) :
    Except Store.Error α × Db :=
  match studyLoad db.store id with
  | none => (.error (.refused .unknownStudy), db)
  | some p => ((f p).mapError .refused, db)

/-- The model runs the operations as the PostgreSQL runtime does, on loads of the store. -/
instance {Outcome : Type} : Runtime (Model Outcome) where
  register spec := fun host db =>
    transact (fun st => some (accountLoad st spec.budgetAccount))
      (fun p => (p.register host ⟨db.identity⟩ spec).map fun p' => (⟨db.identity⟩, p')) (db.draw 3)
  enroll id unit data := fun host db =>
    transact (studyLoad · id) (fun p => p.enroll host id unit data (db.ticket 0)) (db.draw 1)
  score id unit arm value := fun host db =>
    transact (studyLoad · id) (fun p => (p.score host id unit arm value).map fun p' => ((), p')) db
  admit id unit := fun host db => transact (studyLoad · id) (fun p => p.admit host id unit) db
  evaluate id verdicts := fun host db =>
    transact (studyLoad · id)
      (fun p => p.evaluate host id (sortVerdicts verdicts) ⟨db.identity⟩) (db.draw 3)
  resume id := fun host db =>
    snapshot id (fun p => do
      let e ← p.resume host id ⟨db.identity⟩
      if (p.evaluation e.id).isNone && (db.store.evaluation e.id).isSome then
        throw .duplicateEvaluation
      pure e) (db.draw 3)
  read id := fun _ db => snapshot id (Store.read id) db

/-- The model as a storage backend: a run is the evaluation of the program. -/
def model {Outcome : Type} (host : Host Outcome) : Storage (Model Outcome) Store.Error where
  State := Db
  view := Db.store
  key := id
  Runs x db r db' := x host db = (r, db')

private theorem studyLoad_loads {st p : Store} {id : StudyId} (h : studyLoad st id = some p) :
    ∃ s, s.id = id ∧ LoadsStudy st s p := by
  unfold studyLoad at h
  cases hs : st.study id with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, Option.map_some, Option.some.injEq] at h
    have hid := (Store.study_eq_some hs).2
    exact ⟨s, hid, hid ▸ hs, _, _, .refl _, .refl _, h.symm⟩

private theorem accountLoad_loads (st : Store) (account : Option AccountId) :
    LoadsAccount st account (accountLoad st account) := by
  cases account with
  | none => rfl
  | some a =>
    cases hb : st.budget a with
    | none => simp only [LoadsAccount, accountLoad, hb]
    | some b =>
      simp only [LoadsAccount, accountLoad, hb]
      exact ⟨_, .refl _, rfl⟩

private theorem map_ok {α : Type} {x : Except Savi.Error Store} {a b : α} {p' : Store}
    (h : (x.map fun p' => (a, p')) = .ok (b, p')) : x = .ok p' ∧ b = a := by
  cases x with
  | error e => cases h
  | ok q =>
    cases h
    exact ⟨rfl, rfl⟩

private theorem transact_spec {α : Type} {load : Store → Option Store}
    {f : Store → Except Savi.Error (α × Store)} {db db' : Db} {r : Except Store.Error α}
    (h : transact load f db = (r, db')) :
    (db'.store = db.store ∧ ∀ a, r ≠ .ok a) ∨
      ∃ a p p', load db.store = some p ∧ f p = .ok (a, p') ∧
        Commits db.store p p' db'.store ∧ ∀ b, r = .ok b → b = a := by
  unfold transact at h
  split at h
  · cases h
    exact Or.inl ⟨rfl, fun _ h => by cases h⟩
  · split at h
    · cases h
      exact Or.inl ⟨rfl, fun _ h => by cases h⟩
    · rename_i hf
      split at h
      · cases h
        exact Or.inl ⟨rfl, fun _ h => by cases h⟩
      · rename_i hcommit
        cases h
        unfold commit at hcommit
        split at hcommit
        · rename_i hfresh
          cases hcommit
          exact Or.inr ⟨_, _, _, ‹_›, hf, ⟨hfresh.1, hfresh.2, rfl⟩,
            fun _ hb => (Except.ok.inj hb).symm⟩
        · cases hcommit

private theorem snapshot_spec {α : Type} {id : StudyId} {f : Store → Except Savi.Error α}
    {db db' : Db} {r : Except Store.Error α} (h : snapshot id f db = (r, db')) :
    db'.store = db.store := by
  unfold snapshot at h
  split at h <;> (cases h; rfl)

private theorem snapshot_result {α : Type} {id : StudyId} {f : Store → Except Savi.Error α}
    {db db' : Db} {a : α} (h : snapshot id f db = (.ok a, db')) :
    ∃ s p, s.id = id ∧ LoadsStudy db.store s p ∧ f p = .ok a := by
  unfold snapshot at h
  split at h
  · cases h
  · rename_i p hload
    obtain ⟨s, hs, hp⟩ := studyLoad_loads hload
    refine ⟨s, p, hs, hp, ?_⟩
    cases hf : f p <;> rw [hf] at h <;> cases h
    rfl

/-- The model meets `Storage.Transactional`. -/
example {Outcome : Type} (host : Host Outcome) : (model host).Transactional host where
  register spec := fun db r db' h => by
    rcases transact_spec h with hback | ⟨a, p, p', hload, hf, hc, hr⟩
    · exact Or.inl hback
    · cases Option.some.inj hload
      obtain ⟨hreg, ha⟩ := map_ok hf
      refine Or.inr ⟨⟨db.identity⟩, accountLoad db.store spec.budgetAccount, p', ?_, hc,
        fun b hb => (hr b hb).trans ha⟩
      exact ⟨accountLoad_loads _ _, hreg⟩
  enroll id unit data := fun db r db' h => by
    rcases transact_spec h with hback | ⟨a, p, p', hload, hf, hc, hr⟩
    · exact Or.inl hback
    · obtain ⟨s, rfl, hp⟩ := studyLoad_loads hload
      refine Or.inr ⟨a, p, p', ?_, hc, hr⟩
      exact ⟨s, db.ticket 0, rfl, hp, hf⟩
  score id unit arm value := fun db r db' h => by
    rcases transact_spec h with hback | ⟨a, p, p', hload, hf, hc, hr⟩
    · exact Or.inl hback
    · obtain ⟨s, rfl, hp⟩ := studyLoad_loads hload
      refine Or.inr ⟨a, p, p', ?_, hc, hr⟩
      exact ⟨s, rfl, hp, (map_ok hf).1⟩
  admit id unit := fun db r db' h => by
    rcases transact_spec h with hback | ⟨a, p, p', hload, hf, hc, hr⟩
    · exact Or.inl hback
    · obtain ⟨s, rfl, hp⟩ := studyLoad_loads hload
      refine Or.inr ⟨a, p, p', ?_, hc, hr⟩
      exact ⟨s, rfl, hp, hf⟩
  evaluate id verdicts := fun db r db' h => by
    rcases transact_spec h with hback | ⟨a, p, p', hload, hf, hc, hr⟩
    · exact Or.inl hback
    · obtain ⟨s, rfl, hp⟩ := studyLoad_loads hload
      refine Or.inr ⟨a, p, p', ?_, hc, hr⟩
      exact ⟨s, ⟨db.identity⟩, rfl, hp, hf⟩
  resume _ := fun db _ _ h => (snapshot_spec h : _ = (db.draw 3).store)
  read _ := fun _ _ _ h => snapshot_spec h
  resumeResult id db e db' h := by
    obtain ⟨s, p, rfl, hp, hf⟩ := snapshot_result h
    refine ⟨s, p, ⟨db.identity⟩, rfl, hp, ?_⟩
    cases he : p.resume host s.id ⟨db.identity⟩ with
    | error err => rw [he] at hf; cases hf
    | ok a =>
      simp only [he, Bind.bind, Except.bind] at hf
      split at hf
      · cases hf
      · rename_i hfresh
        cases hf
        exact ⟨rfl, fun hn => Option.not_isSome_iff_eq_none.mp fun hy =>
          hfresh (Bool.and_eq_true_iff.mpr ⟨hn, hy⟩)⟩
  readResult id db v db' h := by
    obtain ⟨s, p, rfl, hp, hf⟩ := snapshot_result h
    exact ⟨s, p, rfl, hp, hf⟩
  keyFixed _ _ _ _ := rfl

/-- `Postgres.Faithful` is `Storage.Transactional` at the PostgreSQL runtime. -/
example {Outcome : Type} (B : Storage (Postgres Outcome) Store.Error) (env : Env Outcome) :
    Postgres.Faithful B env = B.Transactional env.host := rfl

/-- The ticket source of the in-memory runtime the model is compared with: a counter. -/
instance : TicketSource (StateM Nat) where
  draw := modifyGet fun n => (⟨n % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, n + 1)

/-- What a program returns on the model from the fixtures' budgets. -/
def onModel {α : Type} (x : Model Rat α) : Option α :=
  (x Scripts.host ⟨Store.initial Scripts.budgets, 0⟩).1.toOption

/-- What a program returns on the in-memory runtime from the fixtures' budgets. -/
def inMemory {α : Type} (x : InMemory Rat (StateM Nat) α) : Option α :=
  (((x.run Scripts.host (Store.initial Scripts.budgets)).run 0).1.map (·.1)).toOption

/-- The model runs every operation to success and returns what the in-memory runtime
returns, the verdicts of an evaluation in the stored order. -/
def modelTests : Check Unit := do
  check "model: a scored study runs" (onModel (Scripts.scored _)).isSome
  checkEq "model: a scored study as in memory" (onModel (Scripts.scored _))
    (inMemory (Scripts.scored _))
  check "model: charged registrations run" (onModel (Scripts.budget _)).isSome
  checkEq "model: charged registrations as in memory" (onModel (Scripts.budget _))
    (inMemory (Scripts.budget _))
  check "model: an evaluation of unordered verdicts runs"
    (onModel (Scripts.conditions _ Scripts.mixedVerdicts)).isSome
  checkEq "model: unordered verdicts stored in order"
    (onModel (Scripts.conditions _ Scripts.mixedVerdicts))
    (inMemory (Scripts.conditions _ Scripts.sortedVerdicts))

  let setup : Model Rat (StudyId × StudyId) := do
    let a ← Runtime.register Scripts.scoredSpec
    let b ← Runtime.register Scripts.scoredSpec
    let _ ← Runtime.evaluate a Scripts.holds
    pure (a, b)
  match setup Scripts.host ⟨Store.initial [], 0⟩ with
  | (.error _, _) => check "model: two registered studies" false
  | (.ok (a, b), db) =>
    let replay := { db with drawn := db.drawn - 3 }
    check "model: cache hit keeps its identity"
      ((Runtime.resume a : Model Rat _) Scripts.host replay).1.toOption.isSome
    check "model: rebuild refuses another study's identity" <|
      match ((Runtime.resume b : Model Rat _) Scripts.host replay).1 with
      | .error (.refused .duplicateEvaluation) => true
      | _ => false

/-! ### The relational emulator of the checked queries

The emulator of `Test.SqlEmulator` from the fixtures' budgets: the runtime
over its queries (`SqlRuntime`) is the code the PostgreSQL runtime runs.
-/

namespace Emulator

open SaviDb.Queries

/-- A run of the runtime over the emulator from the fixtures' budgets. -/
def run {α : Type} (x : SqlRuntime backend Scripts.host α) :
    Option (Except Store.Error α × Tables) :=
  (tables Scripts.budgets).toOption.map fun t => (x : Emu α) t

/-- What a program of the runtime returns on the emulator from the fixtures' budgets. -/
def returns {α : Type} (x : SqlRuntime backend Scripts.host α) : Option α :=
  (run x).bind (·.1.toOption)

/-- Inserts against the order of the keys: the enrollments of ordinals `2` and `1` of a study
around one of another study, its admissions of positions `1` and `0`, its evaluations of
prefix lengths `2`, `1` and `1`, and the components `1` and `0` and the verdicts `"b"` and
`"a"` of the evaluation inserted first. -/
def unordered : Emu Unit := do
  let id : StudyId := ⟨"study"⟩
  let enrollment (n : Nat) : Enrollment := ⟨n, ⟨toString n⟩, ⟨0, by decide⟩, true, none, none⟩
  let evaluation (name : String) (n : Nat) : Evaluation :=
    ⟨⟨name⟩, n, Scripts.digest0, [], 1, [], .continue, Scripts.digest0⟩
  let late := evaluation "late" 2
  let _ ← session.insertEnrollment (← MonadExcept.ofExcept (enrollmentParams id (enrollment 2)))
  let _ ← session.insertEnrollment
    (← MonadExcept.ofExcept (enrollmentParams ⟨"other"⟩ (enrollment 0)))
  let _ ← session.insertEnrollment (← MonadExcept.ofExcept (enrollmentParams id (enrollment 1)))
  let _ ← session.insertAdmission (← MonadExcept.ofExcept (admissionParams id ⟨1, ⟨"1"⟩⟩))
  let _ ← session.insertAdmission (← MonadExcept.ofExcept (admissionParams id ⟨0, ⟨"0"⟩⟩))
  let _ ← session.insertEvaluation (← MonadExcept.ofExcept (evaluationParams id late))
  let _ ← session.insertEvaluation
    (← MonadExcept.ofExcept (evaluationParams id (evaluation "early" 1)))
  let _ ← session.insertEvaluation
    (← MonadExcept.ofExcept (evaluationParams id (evaluation "again" 1)))
  let _ ← session.insertEvaluationComponent
    (← MonadExcept.ofExcept (componentParams late 1 (3 / 2)))
  let _ ← session.insertEvaluationComponent
    (← MonadExcept.ofExcept (componentParams late 0 (1 / 2)))
  let _ ← session.insertVerdict (verdictParams late ⟨"b", true, Scripts.digest0⟩)
  let _ ← session.insertVerdict (verdictParams late ⟨"a", false, Scripts.digest0⟩)

/-- What the selects of the study return after `unordered`, decoded: the ordinals, the
positions, the identities and prefix lengths of the evaluations, and the components and the
condition names of the evaluation inserted first. -/
def unorderedSelects :
    Emu (List Nat × List Nat × List (String × Nat) × List Rat × List String) := do
  unordered
  let enrollments ← MonadExcept.ofExcept
    ((← session.selectEnrollments ⟨"study"⟩).toList.mapM enrollmentOfRow)
  let admissions ← MonadExcept.ofExcept
    ((← session.selectAdmissions ⟨"study"⟩).toList.mapM admissionOfRow)
  let evaluations ← MonadExcept.ofExcept
    ((← session.selectEvaluations ⟨"study"⟩).toList.mapM headerOfRow)
  let components ← MonadExcept.ofExcept
    (componentsOf "late" (← session.selectEvaluationComponents ⟨"study"⟩).toList)
  let verdicts ← MonadExcept.ofExcept
    (verdictsOf "late" (← session.selectVerdicts ⟨"study"⟩).toList)
  pure (enrollments.map (·.ordinal), admissions.map (·.position),
    evaluations.map (fun e => (e.id.value, e.prefixLength)), components, verdicts.map (·.name))

end Emulator

/-- The runtime over the emulator runs every fixture study to success and returns what the
in-memory runtime returns, on rows of the generated types; a refused transaction writes
nothing. -/
def emulatorTests : Check Unit := do
  check "emulator: a scored study runs" (Emulator.returns (Scripts.scored _)).isSome
  checkEq "emulator: a scored study as in memory" (Emulator.returns (Scripts.scored _))
    (inMemory (Scripts.scored _))
  checkEq "emulator: a vetoed study as in memory" (Emulator.returns (Scripts.veto _))
    (inMemory (Scripts.veto _))
  checkEq "emulator: an exhausted study as in memory" (Emulator.returns (Scripts.exhausted _))
    (inMemory (Scripts.exhausted _))
  checkEq "emulator: a direct study as in memory" (Emulator.returns (Scripts.direct _))
    (inMemory (Scripts.direct _))
  checkEq "emulator: a paired study as in memory" (Emulator.returns (Scripts.paired _))
    (inMemory (Scripts.paired _))
  checkEq "emulator: a predictable stake rule as in memory"
    (Emulator.returns (Scripts.predictable _)) (inMemory (Scripts.predictable _))
  check "emulator: charged registrations run" (Emulator.returns (Scripts.budget _)).isSome
  checkEq "emulator: charged registrations as in memory" (Emulator.returns (Scripts.budget _))
    (inMemory (Scripts.budget _))
  check "emulator: an evaluation of unordered verdicts runs"
    (Emulator.returns (Scripts.conditions _ Scripts.mixedVerdicts)).isSome
  checkEq "emulator: unordered verdicts stored in order"
    (Emulator.returns (Scripts.conditions _ Scripts.mixedVerdicts))
    (inMemory (Scripts.conditions _ Scripts.sortedVerdicts))

  match Emulator.run (Scripts.scored _) with
  | some (.ok _, t) =>
    checkEq "emulator: the study row stores the specification text"
      (t.studies.map (·.row.val.specification)) [Json.specToText Scripts.scoredSpec]
    check "emulator: the study row is terminal"
      (t.studies.all fun s => s.row.val.status == .terminal && s.row.val.terminalEvaluation.isSome)
    checkEq "emulator: the rows of three units and three evaluations"
      (t.enrollments.length, t.scores.length, t.admissions.length, t.evaluations.length,
        t.verdicts.length)
      (3, 3, 3, 3, 3)
    checkEq "emulator: score rows decode to the scores stored"
      (t.scores.map fun x => Codec.ratOfPair x.2.row.val.valueNumerator x.2.row.val.valueDenominator)
      (t.scores.map fun x => some x.2.value.value)
    check "emulator: the store is settled" (Decidable.decide t.view.Settled)
  | _ => check "emulator: the tables of a scored study" false

  let refused : SqlRuntime Emulator.backend Scripts.host StudyId := do
    let _ ← Scripts.budget _
    Runtime.register Scripts.budgetSpec
  check "emulator: a refused registration writes nothing" <|
    match Emulator.run refused with
    | some (.error (.refused .budgetExceeded), t) => t.studies.length == 2 && t.charges.length == 2
    | _ => false

/-- Rows inserted against the order of their keys stay in insertion order in their tables,
come back from each select in the order of its `ORDER BY`, evaluations of one prefix length in
insertion order, and are held by the store in the order the selects return. -/
def emulatorOrderTests : Check Unit := do
  match (Emulator.tables []).toOption.map Emulator.unorderedSelects with
  | some (.ok (ordinals, positions, evaluations, components, conditions), t) =>
    checkEq "emulator order: enrollment rows as inserted"
      (t.enrollments.map fun x => (x.1, x.2.value.ordinal))
      [("study", 2), ("other", 0), ("study", 1)]
    checkEq "emulator order: admission rows as inserted"
      (t.admissions.map (·.2.value.position)) [1, 0]
    checkEq "emulator order: evaluation rows as inserted"
      (t.evaluations.map (·.2.row.val.id)) ["late", "early", "again"]
    checkEq "emulator order: component rows as inserted" (t.components.map (·.value.1)) [1, 0]
    checkEq "emulator order: verdict rows as inserted" (t.verdicts.map (·.value.name)) ["b", "a"]
    checkEq "emulator order: select_enrollments by ordinal" ordinals [1, 2]
    checkEq "emulator order: select_admissions by position" positions [0, 1]
    checkEq "emulator order: select_evaluations by prefix length, then as inserted" evaluations
      [("early", 1), ("again", 1), ("late", 2)]
    checkEq "emulator order: select_evaluation_components by component" components
      [1 / 2, 3 / 2]
    checkEq "emulator order: select_verdicts by condition" conditions ["a", "b"]
    checkEq "emulator order: the store's enrollments by ordinal"
      ((t.view.enrollments ⟨"study"⟩).map (·.ordinal)) [1, 2]
    checkEq "emulator order: the store's admissions by position"
      ((t.view.admissions ⟨"study"⟩).map (·.position)) [0, 1]
    checkEq "emulator order: the store's evaluations as selected"
      ((t.view.evaluations ⟨"study"⟩).map fun e =>
        (e.id.value, e.components, e.verdicts.map (·.name)))
      [("early", [], []), ("again", [], []), ("late", [1 / 2, 3 / 2], ["a", "b"])]
  | _ => check "emulator order: the rows are inserted" false

def tests : Check Unit := do
  numericTests
  textTests
  jsonTests
  enumTests
  appendedTests
  reportTests
  orderTests
  modelTests
  emulatorTests
  emulatorOrderTests

def main : IO UInt32 := do
  let ((), failures) ← tests.run #[]
  if failures.isEmpty then
    IO.println "store tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
