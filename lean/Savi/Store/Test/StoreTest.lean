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

/-! ### A relational emulator of the checked queries

The database is tables of the generated rows: the specification as JSON
text, rationals as pairs of `numeric`, digests as `bytea`. Each row is
stored with the value it decodes to, in insertion order. A select filters
its table and sorts the rows by the key of its `ORDER BY`, an insert adds
its row after the rows of its table whatever its key, and the runtime over
the queries (`SqlRuntime`) is the code the PostgreSQL runtime runs. The
emulator meets `SqlContract`, so the contract is satisfiable, and the
runtime over it is sound.
-/

namespace Emulator

open SaviDb.Queries

/-- The rows with `x` placed before the first row it sorts before, and last when there is
none. -/
def place {α : Type} (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: l => if before x y then x :: y :: l else y :: place before x l

/-- The rows sorted by `before`, each placed in turn: rows of which neither sorts before the
other stay in insertion order. -/
def ordered {α : Type} (before : α → α → Bool) (l : List α) : List α :=
  l.foldl (fun sorted x => place before x sorted) []

/-- A stored row with the value it decodes to. -/
structure Stored (ρ α : Type) (decode : ρ → Except Store.Error α) where
  /-- The row. -/
  row : ρ
  /-- The value of the row. -/
  value : α
  /-- The row decodes to the value. -/
  decodes : decode row = .ok value

/-- The index and the wealth of an `evaluation_components` row. -/
abbrev componentOfRow (r : SelectEvaluationComponents.Row) : Except Store.Error (Nat × Rat) := do
  let index ← natOf32 "evaluation_components" "component" r.val.component
  let wealth ← ratOf "evaluation_components" "wealth" r.val.wealthNumerator r.val.wealthDenominator
  pure (index, wealth)

/-- An `error_budgets` row. -/
abbrev budgetOfRow (r : SelectBudget.Row) : Except Store.Error ErrorBudget :=
  budgetOf r.val.id r.val.boundNumerator r.val.boundDenominator

/-- An `error_budget_charges` row. -/
abbrev chargeOfRow (r : SelectAccountCharges.Row) : Except Store.Error ErrorBudgetCharge :=
  chargeOf r.val.accountId r.val.studyId r.val.alphaNumerator r.val.alphaDenominator

/-- An `evaluations` row alone. -/
abbrev headerOfRow (r : SelectEvaluations.Row) : Except Store.Error Evaluation :=
  evaluationOfRows none [] r [] []

/-- The tables, in insertion order, the rows of a study with its identity, and the number of
tickets drawn. -/
structure Tables where
  /-- `studies`. -/
  studies : List (Stored SelectStudy.Row Study studyOfRow)
  /-- `enrollments`. -/
  enrollments : List (String × Stored SelectEnrollments.Row Enrollment enrollmentOfRow)
  /-- `scores`. -/
  scores : List (String × Stored SelectScores.Row Score scoreOfRow)
  /-- `admissions`. -/
  admissions : List (String × Stored SelectAdmissions.Row Admission admissionOfRow)
  /-- `exclusions`. -/
  exclusions : List (String × SelectExclusions.Row)
  /-- `evaluations`. -/
  evaluations : List (String × Stored SelectEvaluations.Row Evaluation headerOfRow)
  /-- `evaluation_components`. -/
  components : List (Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)
  /-- `verdicts`. -/
  verdicts : List (Stored SelectVerdicts.Row Verdict verdictOfRow)
  /-- `error_budgets`. -/
  budgets : List (Stored SelectBudget.Row ErrorBudget budgetOfRow)
  /-- `error_budget_charges`. -/
  charges : List (Stored SelectAccountCharges.Row ErrorBudgetCharge chargeOfRow)
  /-- The number of tickets drawn. -/
  drawn : Nat

/-- `ORDER BY ordinal` among the enrollments of a study. -/
def byOrdinal (a b : String × Stored SelectEnrollments.Row Enrollment enrollmentOfRow) : Bool :=
  a.1 == b.1 && decide (a.2.value.ordinal < b.2.value.ordinal)

/-- `ORDER BY position` among the admissions of a study. -/
def byPosition (a b : String × Stored SelectAdmissions.Row Admission admissionOfRow) : Bool :=
  a.1 == b.1 && decide (a.2.value.position < b.2.value.position)

/-- `ORDER BY prefix_length, evaluated_at, id` among the evaluations of a study, with the
order of insertion for `evaluated_at`: evaluations of one prefix length stay in insertion
order, and none ties on `id`. -/
def byPrefix (a b : String × Stored SelectEvaluations.Row Evaluation headerOfRow) : Bool :=
  a.1 == b.1 && decide (a.2.value.prefixLength < b.2.value.prefixLength)

/-- `ORDER BY e.prefix_length, e.evaluated_at, e.id, c.component` among the components of one
evaluation: by component. Rows of different evaluations stay in insertion order, which a load
does not read: it groups the rows by evaluation. -/
def byComponent (a b : Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow) : Bool :=
  a.row.val.evaluationId == b.row.val.evaluationId && decide (a.value.1 < b.value.1)

/-- `ORDER BY e.prefix_length, e.evaluated_at, e.id, v.condition COLLATE "C"` among the verdicts
of one evaluation: by condition name in code-point order. Rows of different evaluations stay in
insertion order, which a load does not read. -/
def byCondition (a b : Stored SelectVerdicts.Row Verdict verdictOfRow) : Bool :=
  a.row.val.evaluationId == b.row.val.evaluationId && decide (a.value.name < b.value.name)

/-- The wealths of the component rows of one evaluation: in the order of their indices when
the indices are `0, 1, ...`, the rows a load decodes, and in insertion order otherwise. -/
def wealthsOf (rows : List (Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)) :
    List Rat :=
  if (ordered byComponent rows).map (·.value.1) = List.range (ordered byComponent rows).length then
    (ordered byComponent rows).map (·.value.2)
  else rows.map (·.value.2)

/-- The component wealths of an evaluation. -/
def Tables.wealths (t : Tables) (id : String) : List Rat :=
  wealthsOf (t.components.filter fun c => c.row.val.evaluationId == id)

/-- The verdicts of an evaluation, in the order of their condition names. -/
def Tables.verdictsFor (t : Tables) (id : String) : List Verdict :=
  (ordered byCondition (t.verdicts.filter fun v => v.row.val.evaluationId == id)).map (·.value)

/-- The evaluation of an `evaluations` row with its components and verdicts, its decision
without failing names. -/
def Tables.evaluation (t : Tables)
    (x : String × Stored SelectEvaluations.Row Evaluation headerOfRow) : Evaluation :=
  { x.2.value with
    components := t.wealths x.2.row.val.id, verdicts := t.verdictsFor x.2.row.val.id }

/-- The tables as a store, the enrollments, admissions and evaluations of each study in the
order their selects return them, every decision without its failing names. -/
def Tables.rows (t : Tables) : Store where
  studies := t.studies.map (·.value)
  enrollmentRows := (ordered byOrdinal t.enrollments).map fun x => (⟨x.1⟩, x.2.value)
  scoreRows := t.scores.map fun x => (⟨x.1⟩, x.2.value)
  admissionRows := (ordered byPosition t.admissions).map fun x => (⟨x.1⟩, x.2.value)
  exclusionRows := t.exclusions.map fun x => (⟨x.1⟩, exclusionOfRow x.2)
  evaluationRows := (ordered byPrefix t.evaluations).map fun x => (⟨x.1⟩, t.evaluation x)
  errorBudgets := t.budgets.map (·.value)
  errorBudgetCharges := t.charges.map (·.value)

/-- The store with every decision rebuilt from its label, as a load rebuilds it. -/
def rebuild (st : Store) : Store :=
  { st with evaluationRows := st.evaluationRows.map fun r =>
      (r.1, { r.2 with decision := Decision.ofLabel r.2.decision.toLabel (st.failing r.1 r.2) }) }

/-- The store the tables hold. -/
def Tables.view (t : Tables) : Store := rebuild t.rows

/-- The evaluation of an `evaluations` row in the store the tables hold. -/
def Tables.rebuilt (t : Tables)
    (x : String × Stored SelectEvaluations.Row Evaluation headerOfRow) : Evaluation :=
  { t.evaluation x with
    decision := Decision.ofLabel (t.evaluation x).decision.toLabel
      (t.rows.failing ⟨x.1⟩ (t.evaluation x)) }

/-- A row from its columns, when it passes the checks of its relation and decodes. -/
def stored {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    (decode : { d // valid d } → Except Store.Error α) (data : δ) :
    Except Store.Error (Stored { d // valid d } α decode) :=
  if hv : valid data then
    match hd : decode ⟨data, hv⟩ with
    | .ok x => .ok ⟨⟨data, hv⟩, x, hd⟩
    | .error e => .error e
  else .error (.writeRefused "check")

/-- A program of the emulator: its result and the tables after it. -/
def Emu (α : Type) : Type := Tables → Except Store.Error α × Tables

instance : Monad Emu where
  pure a := fun t => (.ok a, t)
  bind x k := fun t =>
    match x t with
    | (.ok a, t') => k a t'
    | (.error e, t') => (.error e, t')

instance : MonadExcept Store.Error Emu where
  throw e := fun t => (.error e, t)
  tryCatch x handle := fun t =>
    match x t with
    | (.ok a, t') => (.ok a, t')
    | (.error e, t') => handle e t'

instance : TicketSource Emu where
  draw := fun t =>
    (.ok ⟨t.drawn % 2 ^ 53, Nat.mod_lt _ (by decide)⟩, { t with drawn := t.drawn + 1 })

/-- An insert of a row that passes its checks and decodes. -/
def insert {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    (decode : { d // valid d } → Except Store.Error α) (data : δ)
    (add : Stored { d // valid d } α decode → Tables → Tables) : Emu Pgx.Typed.CommandResult :=
  fun t =>
    match stored decode data with
    | .ok s => (.ok ⟨"INSERT 0 1"⟩, add s t)
    | .error e => (.error e, t)

/-- The study row made terminal by `mark_terminal.sql`; other rows as they are. -/
def mark (p : MarkTerminal.Params) (s : Stored SelectStudy.Row Study studyOfRow) :
    Except Store.Error (Stored SelectStudy.Row Study studyOfRow) :=
  if s.row.val.id == p.id then
    stored studyOfRow
      { s.row.val with status := .terminal, terminalEvaluation := some p.terminalEvaluation }
  else .ok s

/-- The queries. A select filters its table, and returns the rows sorted by the key of its
`ORDER BY` when it has one: enrollments by ordinal, admissions by position, evaluations by
prefix length and then as inserted, components by component and verdicts by condition name
within their evaluation. An insert adds the row its parameters make after the rows of its
table, whatever its key, refused unless the row passes its checks and decodes;
`insert_study.sql` and `insert_evaluation.sql` insert nothing under a stored identity, and no
component or verdict is stored before its evaluation. `mark_terminal.sql` updates an active
study. -/
def session : SqlSession Emu where
  selectStudy p := fun t =>
    (.ok ((t.studies.find? fun s => s.row.val.id == p.id).map (·.row)), t)
  lockStudy p := fun t =>
    (.ok ((t.studies.find? fun s => s.row.val.id == p.id).map fun _ =>
      ⟨⟨p.id⟩, (LockStudy.specializedPred_iff_validPred _).mp trivial⟩), t)
  selectEnrollments p := fun t =>
    (.ok ((ordered byOrdinal (t.enrollments.filter fun x => x.1 == p.studyId)).map
      (·.2.row)).toArray, t)
  selectScores p := fun t =>
    (.ok ((t.scores.filter fun x => x.1 == p.studyId).map (·.2.row)).toArray, t)
  selectAdmissions p := fun t =>
    (.ok ((ordered byPosition (t.admissions.filter fun x => x.1 == p.studyId)).map
      (·.2.row)).toArray, t)
  selectExclusions p := fun t =>
    (.ok ((t.exclusions.filter fun x => x.1 == p.studyId).map (·.2)).toArray, t)
  selectEvaluations p := fun t =>
    (.ok ((ordered byPrefix (t.evaluations.filter fun x => x.1 == p.studyId)).map
      (·.2.row)).toArray, t)
  selectEvaluationComponents p := fun t =>
    (.ok ((ordered byComponent (t.components.filter fun c => t.evaluations.any fun x =>
      x.1 == p.studyId && x.2.row.val.id == c.row.val.evaluationId)).map (·.row)).toArray, t)
  selectVerdicts p := fun t =>
    (.ok ((ordered byCondition (t.verdicts.filter fun v => t.evaluations.any fun x =>
      x.1 == p.studyId && x.2.row.val.id == v.row.val.evaluationId)).map (·.row)).toArray, t)
  selectBudget p := fun t =>
    (.ok ((t.budgets.find? fun b => b.row.val.id == p.id).map (·.row)), t)
  lockBudget p := fun t =>
    (.ok ((t.budgets.find? fun b => b.row.val.id == p.id).map fun _ =>
      ⟨⟨p.id⟩, (LockBudget.specializedPred_iff_validPred _).mp trivial⟩), t)
  selectAccountCharges p := fun t =>
    (.ok ((t.charges.filter fun c => c.row.val.accountId == p.accountId).map (·.row)).toArray, t)
  selectEvaluationId p := fun t =>
    (.ok ((t.evaluations.find? fun x => x.2.row.val.id == p.id).map fun _ =>
      ⟨⟨p.id⟩, (SelectEvaluationId.specializedPred_iff_validPred _).mp trivial⟩), t)
  insertStudy p := fun t =>
    if t.studies.any fun s => s.row.val.id == p.id then (.ok ⟨"INSERT 0 0"⟩, t)
    else
      insert studyOfRow ⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, .active, none⟩
        (fun s t => { t with studies := t.studies ++ [s] }) t
  insertCharge p :=
    insert chargeOfRow ⟨p.accountId, p.studyId, p.alphaNumerator, p.alphaDenominator⟩
      fun s t => { t with charges := t.charges ++ [s] }
  insertEnrollment p :=
    insert enrollmentOfRow ⟨p.ordinal, p.unitId, p.ticket, p.selected, p.arm,
      p.propensityNumerator, p.propensityDenominator⟩
      fun s t => { t with enrollments := t.enrollments ++ [(p.studyId, s)] }
  insertScore p :=
    insert scoreOfRow ⟨p.unitId, p.arm, p.valueNumerator, p.valueDenominator, p.clipped⟩
      fun s t => { t with scores := t.scores ++ [(p.studyId, s)] }
  insertAdmission p :=
    insert admissionOfRow ⟨p.position, p.unitId⟩
      fun s t => { t with admissions := t.admissions ++ [(p.studyId, s)] }
  insertExclusion p := fun t =>
    (.ok ⟨"INSERT 0 1"⟩, { t with exclusions := t.exclusions ++ [(p.studyId,
      ⟨⟨p.unitId, p.rule⟩, (SelectExclusions.specializedPred_iff_validPred _).mp trivial⟩)] })
  insertEvaluation p := fun t =>
    if t.evaluations.any fun x => x.2.row.val.id == p.id then (.ok ⟨"INSERT 0 0"⟩, t)
    else if (t.components.any fun c => c.row.val.evaluationId == p.id) ||
        (t.verdicts.any fun v => v.row.val.evaluationId == p.id) then
      (.error (.writeRefused "insert_evaluation"), t)
    else
      insert headerOfRow (evaluationData p)
        (fun s t => { t with evaluations := t.evaluations ++ [(p.studyId, s)] }) t
  insertEvaluationComponent p :=
    insert componentOfRow (componentData p) fun s t => { t with components := t.components ++ [s] }
  insertVerdict p := fun t =>
    match hd : verdictOfRow (verdictRow p) with
    | .ok v => (.ok ⟨"INSERT 0 1"⟩, { t with verdicts := t.verdicts ++ [⟨verdictRow p, v, hd⟩] })
    | .error e => (.error e, t)
  markTerminal p := fun t =>
    if t.studies.any fun s => s.row.val.id == p.id && s.row.val.status == .active &&
        s.row.val.terminalEvaluation.isNone then
      match t.studies.mapM (mark p) with
      | .ok studies => (.ok ⟨"UPDATE 1"⟩, { t with studies := studies })
      | .error e => (.error e, t)
    else (.ok ⟨"UPDATE 0"⟩, t)

/-- The backend: one session. A read-only transaction discards what its body wrote. A writing
transaction keeps what its body wrote when the body returns and discards it otherwise. -/
def backend : SqlBackend Emu where
  Session := Unit
  ops := fun _ => session
  transact readOnly body := fun t =>
    if readOnly then ((body () t).1, t)
    else
      match body () t with
      | (.ok a, t') => (.ok a, t')
      | (.error e, _) => (.error e, t)

/-- The emulator as a storage backend: a run is the evaluation of the program. -/
def storage : Storage Emu Store.Error where
  State := Tables
  view := Tables.view
  key := id
  Runs x t r t' := x t = (r, t')

/-! The emulator meets the contract. -/

private theorem bind_ok {α β : Type} {x : Except Store.Error α} {f : α → Except Store.Error β}
    {b : β} : x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem stored_val {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {s : Stored { d // valid d } α decode} (h : stored decode data = .ok s) : s.row.val = data := by
  unfold stored at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

/-- A row with the columns of a stored row decodes to its value. -/
private theorem stored_eq {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {s : Stored { d // valid d } α decode} (h : stored decode data = .ok s)
    {row : { d // valid d }} {x : α} (hrow : row.val = data) (hx : decode row = .ok x) :
    x = s.value := by
  have : row = s.row := Subtype.ext (hrow.trans (stored_val h).symm)
  rw [this, s.decodes] at hx
  exact (Except.ok.inj hx).symm

private theorem insert_ok {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {add : Stored { d // valid d } α decode → Tables → Tables} {t t' : Tables}
    {c : Pgx.Typed.CommandResult} (h : insert decode data add t = (.ok c, t')) :
    ∃ s, stored decode data = .ok s ∧ t' = add s t := by
  unfold insert at h
  split at h
  · rename_i s hs
    exact ⟨s, hs, (Prod.mk.inj h).2.symm⟩
  · cases h

private theorem mapM_rowsOf {β ρ α : Type} {decode : ρ → Except Store.Error α}
    (g : β → Stored ρ α decode) (l : List β) :
    (l.map fun x => (g x).row).mapM decode = .ok (l.map fun x => (g x).value) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.mapM_cons, (g x).decodes, ih]
    rfl

private theorem mapM_rows {ρ α : Type} {decode : ρ → Except Store.Error α}
    (l : List (Stored ρ α decode)) :
    (l.map fun x => x.row).mapM decode = .ok (l.map fun x => x.value) :=
  mapM_rowsOf (fun x => x) l

private theorem mapM_rows₂ {κ ρ α : Type} {decode : ρ → Except Store.Error α}
    (l : List (κ × Stored ρ α decode)) :
    (l.map fun x => x.2.row).mapM decode = .ok (l.map fun x => x.2.value) :=
  mapM_rowsOf (fun x => x.2) l

private theorem rowsOf_map {β α : Type} (f : β → α) (key : β → String) (l : List β) (id : String) :
    rowsOf (l.map fun x => ((⟨key x⟩ : StudyId), f x)) ⟨id⟩ =
      (l.filter fun x => key x == id).map f := by
  unfold rowsOf
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : key x = id
    · simpa [List.filter_cons, hx] using ih
    · simpa [List.filter_cons, hx] using ih

/-! The order of the rows. -/

/-- A row that sorts before no row is placed last. -/
private theorem place_last {α : Type} {before : α → α → Bool} {x : α} :
    ∀ {l : List α}, (∀ y ∈ l, before x y = false) → place before x l = l ++ [x]
  | [], _ => rfl
  | y :: l, h => by
    rw [place, h y (List.mem_cons_self ..), ite_eq_right Bool.false_ne_true,
      place_last fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

private theorem mem_place {α : Type} {before : α → α → Bool} {x y : α} :
    ∀ {l : List α}, y ∈ place before x l ↔ y = x ∨ y ∈ l
  | [] => by simp [place]
  | z :: l => by
    unfold place
    split
    · simp
    · rw [List.mem_cons, mem_place, List.mem_cons, or_left_comm]

private theorem length_place {α : Type} {before : α → α → Bool} {x : α} :
    ∀ l : List α, (place before x l).length = l.length + 1
  | [] => rfl
  | y :: l => by
    unfold place
    split
    · rfl
    · rw [List.length_cons, length_place l, List.length_cons]

/-- Placing a row among the rows a predicate keeps, when the predicate agrees on the row and
on every row it sorts before. -/
private theorem place_filter {α : Type} {before : α → α → Bool} {p : α → Bool} {x : α}
    (h : ∀ y, before x y = true → p y = p x) :
    ∀ l : List α, (place before x l).filter p =
      if p x then place before x (l.filter p) else l.filter p
  | [] => by cases hx : p x <;> simp [place, hx]
  | y :: l => by
    by_cases hxy : before x y = true
    · have hy := h y hxy
      rw [place, ite_eq_left hxy]
      cases hx : p x
      · rw [hx] at hy
        simp [hx, hy]
      · rw [hx] at hy
        simp [hx, hy, place, hxy]
    · rw [place, ite_eq_right hxy, List.filter_cons, place_filter h l]
      cases hx : p x <;> cases hy : p y <;> simp [hy, place, hxy]

private theorem mem_foldl_place {α : Type} {before : α → α → Bool} {y : α} :
    ∀ l acc : List α, y ∈ l.foldl (fun sorted x => place before x sorted) acc ↔ y ∈ acc ∨ y ∈ l
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, mem_foldl_place l, mem_place, List.mem_cons, or_comm (a := y = x),
      or_assoc]

private theorem length_foldl_place {α : Type} {before : α → α → Bool} :
    ∀ l acc : List α,
      (l.foldl (fun sorted x => place before x sorted) acc).length = acc.length + l.length
  | [], acc => rfl
  | x :: l, acc => by
    rw [List.foldl_cons, length_foldl_place l, length_place, List.length_cons]
    omega

private theorem filter_foldl_place {α : Type} {before : α → α → Bool} {p : α → Bool}
    (h : ∀ x y, before x y = true → p y = p x) :
    ∀ l acc : List α, (l.foldl (fun sorted x => place before x sorted) acc).filter p =
      (l.filter p).foldl (fun sorted x => place before x sorted) (acc.filter p)
  | [], acc => rfl
  | x :: l, acc => by
    rw [List.foldl_cons, filter_foldl_place h l, place_filter (h x), List.filter_cons]
    cases p x <;> rfl

private theorem mem_ordered {α : Type} {before : α → α → Bool} {y : α} {l : List α} :
    y ∈ ordered before l ↔ y ∈ l := by
  rw [ordered, mem_foldl_place]
  simp

private theorem length_ordered {α : Type} (before : α → α → Bool) (l : List α) :
    (ordered before l).length = l.length := by
  rw [ordered, length_foldl_place]
  simp

/-- Sorting the rows a predicate keeps, when the predicate agrees on every two rows one of
which sorts before the other: the kept rows of the sorted rows. -/
private theorem ordered_filter {α : Type} {before : α → α → Bool} {p : α → Bool}
    (h : ∀ x y, before x y = true → p y = p x) (l : List α) :
    (ordered before l).filter p = ordered before (l.filter p) :=
  filter_foldl_place h l []

private theorem ordered_append {α : Type} (before : α → α → Bool) (l : List α) (x : α) :
    ordered before (l ++ [x]) = place before x (ordered before l) := by
  simp [ordered, List.foldl_append]

/-- A row that sorts before no row is sorted last. -/
private theorem ordered_last {α : Type} {before : α → α → Bool} {l : List α} {x : α}
    (h : ∀ y ∈ l, before x y = false) : ordered before (l ++ [x]) = ordered before l ++ [x] := by
  rw [ordered_append]
  exact place_last fun y hy => h y (mem_ordered.mp hy)

/-- The rows of a study among sorted rows are its rows, sorted, when only rows of one study
sort before one another. -/
private theorem rowsOf_ordered {β α : Type} {before : String × β → String × β → Bool}
    (hstudy : ∀ a b, before a b = true → a.1 = b.1) (f : String × β → α)
    (l : List (String × β)) (id : String) :
    rowsOf ((ordered before l).map fun x => ((⟨x.1⟩ : StudyId), f x)) ⟨id⟩ =
      (ordered before (l.filter fun x => x.1 == id)).map f :=
  (rowsOf_map f (·.1) (ordered before l) id).trans
    (congrArg (List.map f)
      (ordered_filter (fun a b hab => congrArg (· == id) (hstudy a b hab).symm) l))

private theorem filter_snoc_pos {α : Type} {p : α → Bool} {x : α} (l : List α) (h : p x = true) :
    (l ++ [x]).filter p = l.filter p ++ [x] := by
  simp [List.filter_append, h]

private theorem filter_snoc_neg {α : Type} {p : α → Bool} {x : α} (l : List α) (h : p x = false) :
    (l ++ [x]).filter p = l.filter p := by
  simp [List.filter_append, h]

private theorem mapM_values {β ρ α : Type} {decode : ρ → Except Store.Error α} (g : β → ρ)
    (v : β → α) :
    ∀ l : List β, (∀ x ∈ l, decode (g x) = .ok (v x)) → (l.map g).mapM decode = .ok (l.map v)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_values g v l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

private theorem find?_values {ρ α : Type} {decode : ρ → Except Store.Error α}
    (l : List (Stored ρ α decode)) (p : α → Bool) (q : ρ → Bool)
    (h : ∀ s ∈ l, p s.value = q s.row) :
    (l.map (·.value)).find? p = (l.find? fun s => q s.row).map (·.value) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, h s (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    cases q s.row <;> rfl

private theorem studyOfRow_id {r : SelectStudy.Row} {x : Study} (h : studyOfRow r = .ok x) :
    x.id = ⟨r.val.id⟩ := by
  unfold studyOfRow at h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  cases h
  rfl

private theorem budgetOf_id {id : String} {n d : Pg.PgNumeric} {x : ErrorBudget}
    (h : budgetOf id n d = .ok x) : x.id = ⟨id⟩ := by
  unfold budgetOf at h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  cases h
  rfl

private theorem chargeOf_ids {a s : String} {n d : Pg.PgNumeric} {x : ErrorBudgetCharge}
    (h : chargeOf a s n d = .ok x) : x.account = ⟨a⟩ ∧ x.study = ⟨s⟩ := by
  unfold chargeOf at h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  cases h
  exact ⟨rfl, rfl⟩

/-- A header carries no component, no verdict and no failing name. -/
private theorem header_fields {r : SelectEvaluations.Row} {x : Evaluation}
    (h : headerOfRow r = .ok x) :
    x.id = ⟨r.val.id⟩ ∧ x.components = [] ∧ x.verdicts = [] ∧
      x.decision = Decision.ofLabel x.decision.toLabel [] := by
  obtain ⟨hid, -, hx⟩ := evaluationOfRows_header h
  exact ⟨hid, (congrArg Evaluation.components hx).symm, (congrArg Evaluation.verdicts hx).symm,
    (congrArg Evaluation.decision hx).symm⟩

/-! Rebuilding. -/

private theorem rowsOf_rebuild (rows : List (StudyId × Evaluation))
    (g : StudyId → Evaluation → Evaluation) (id : StudyId) :
    rowsOf (rows.map fun r => (r.1, g r.1 r.2)) id = (rowsOf rows id).map (g id) := by
  unfold rowsOf
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    by_cases hr : r.1 = id
    · simpa [List.filter_cons, hr] using ih
    · simpa [List.filter_cons, hr] using ih

private theorem terminalVerdicts_rebuild (st : Store) (id : StudyId) (t : EvaluationId) :
    (rebuild st).terminalVerdicts id t = st.terminalVerdicts id t := by
  unfold Store.terminalVerdicts
  have hev : (rebuild st).evaluations id = (st.evaluations id).map fun e =>
      { e with decision := Decision.ofLabel e.decision.toLabel (st.failing id e) } :=
    rowsOf_rebuild st.evaluationRows
      (fun id e => { e with decision := Decision.ofLabel e.decision.toLabel (st.failing id e) }) id
  rw [hev, List.find?_map,
    show ((fun e : Evaluation => Decidable.decide (e.id = t)) ∘ fun e : Evaluation =>
      { e with decision := Decision.ofLabel e.decision.toLabel (st.failing id e) }) =
        fun e : Evaluation => Decidable.decide (e.id = t) from rfl]
  cases (st.evaluations id).find? fun e => Decidable.decide (e.id = t) <;> rfl

private theorem failing_rebuild (st : Store) (id : StudyId) (e : Evaluation) (d : Decision) :
    (rebuild st).failing id { e with decision := d } = st.failing id e := by
  simp only [Store.failing, terminalVerdicts_rebuild]
  rfl

private theorem rebuild_rebuilt (st : Store) : (rebuild st).Rebuilt := by
  intro r hr
  obtain ⟨r₀, -, rfl⟩ := List.mem_map.mp hr
  simp only [failing_rebuild, Decision.toLabel_ofLabel]

private theorem rebuild_erased (st : Store) : (rebuild st).erased = st.erased := by
  simp only [rebuild, Store.erased, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp, Evaluation.erased, Decision.toLabel_ofLabel]

private theorem view_erased (t : Tables) : t.view.erased = t.rows.erased := rebuild_erased _

private theorem view_enrollments (t : Tables) (id : String) :
    t.view.enrollments ⟨id⟩ =
      (ordered byOrdinal (t.enrollments.filter fun x => x.1 == id)).map (·.2.value) :=
  rowsOf_ordered (before := byOrdinal) (fun _ _ h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
    (·.2.value) t.enrollments id

private theorem view_admissions (t : Tables) (id : String) :
    t.view.admissions ⟨id⟩ =
      (ordered byPosition (t.admissions.filter fun x => x.1 == id)).map (·.2.value) :=
  rowsOf_ordered (before := byPosition) (fun _ _ h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
    (·.2.value) t.admissions id

/-- The evaluation rows of the view, row by row. -/
private theorem view_evaluationRows (t : Tables) :
    t.view.evaluationRows =
      (ordered byPrefix t.evaluations).map fun x => ((⟨x.1⟩ : StudyId), t.rebuilt x) := by
  simp only [Tables.view, rebuild, Tables.rows, List.map_map]
  rfl

private theorem view_evaluations (t : Tables) (id : String) :
    t.view.evaluations ⟨id⟩ =
      (ordered byPrefix (t.evaluations.filter fun x => x.1 == id)).map t.rebuilt := by
  unfold Store.evaluations
  rw [view_evaluationRows]
  exact rowsOf_ordered (before := byPrefix)
    (fun _ _ h => beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1) t.rebuilt t.evaluations id

/-- An enrollment with an ordinal greater than those of its study's enrollments is sorted
last. -/
private theorem enrollment_last (t : Tables) (sid : String)
    (s : Stored SelectEnrollments.Row Enrollment enrollmentOfRow)
    (h : ∀ e ∈ t.view.enrollments ⟨sid⟩, e.ordinal < s.value.ordinal) :
    ordered byOrdinal (t.enrollments ++ [(sid, s)]) =
      ordered byOrdinal t.enrollments ++ [(sid, s)] := by
  apply ordered_last
  intro y hy
  show (sid == y.1 && decide (s.value.ordinal < y.2.value.ordinal)) = false
  by_cases hsid : sid = y.1
  · have hmem : y.2.value ∈ t.view.enrollments ⟨sid⟩ := by
      rw [view_enrollments]
      exact List.mem_map.mpr ⟨y, mem_ordered.mpr
        (List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr hsid.symm⟩), rfl⟩
    rw [decide_eq_false (Nat.lt_asymm (h _ hmem)), Bool.and_false]
  · rw [beq_eq_false_iff_ne.mpr hsid, Bool.false_and]

/-- An admission with a position greater than those of its study's admissions is sorted
last. -/
private theorem admission_last (t : Tables) (sid : String)
    (s : Stored SelectAdmissions.Row Admission admissionOfRow)
    (h : ∀ a ∈ t.view.admissions ⟨sid⟩, a.position < s.value.position) :
    ordered byPosition (t.admissions ++ [(sid, s)]) =
      ordered byPosition t.admissions ++ [(sid, s)] := by
  apply ordered_last
  intro y hy
  show (sid == y.1 && decide (s.value.position < y.2.value.position)) = false
  by_cases hsid : sid = y.1
  · have hmem : y.2.value ∈ t.view.admissions ⟨sid⟩ := by
      rw [view_admissions]
      exact List.mem_map.mpr ⟨y, mem_ordered.mpr
        (List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr hsid.symm⟩), rfl⟩
    rw [decide_eq_false (Nat.lt_asymm (h _ hmem)), Bool.and_false]
  · rw [beq_eq_false_iff_ne.mpr hsid, Bool.false_and]

/-- An evaluation with a prefix length greater than those of its study's evaluations is
sorted last. -/
private theorem evaluation_last (t : Tables) (sid : String)
    (s : Stored SelectEvaluations.Row Evaluation headerOfRow)
    (h : ∀ e ∈ t.view.evaluations ⟨sid⟩, e.prefixLength < s.value.prefixLength) :
    ordered byPrefix (t.evaluations ++ [(sid, s)]) =
      ordered byPrefix t.evaluations ++ [(sid, s)] := by
  apply ordered_last
  intro y hy
  show (sid == y.1 && decide (s.value.prefixLength < y.2.value.prefixLength)) = false
  by_cases hsid : sid = y.1
  · have hmem : t.rebuilt y ∈ t.view.evaluations ⟨sid⟩ := by
      rw [view_evaluations]
      exact List.mem_map.mpr ⟨y, mem_ordered.mpr
        (List.mem_filter.mpr ⟨hy, beq_iff_eq.mpr hsid.symm⟩), rfl⟩
    have hlt : y.2.value.prefixLength < s.value.prefixLength := h (t.rebuilt y) hmem
    rw [decide_eq_false (Nat.lt_asymm hlt), Bool.and_false]
  · rw [beq_eq_false_iff_ne.mpr hsid, Bool.false_and]

private theorem decide_id (a b : String) :
    Decidable.decide ((⟨a⟩ : StudyId) = ⟨b⟩) = (a == b) := by
  by_cases h : a = b <;> simp [h]

private theorem view_study (t : Tables) (id : String) :
    t.view.study ⟨id⟩ = (t.studies.find? fun s => s.row.val.id == id).map (·.value) :=
  find?_values t.studies (fun s => Decidable.decide (s.id = ⟨id⟩)) (fun r => r.val.id == id)
    fun s _ => by rw [studyOfRow_id s.decodes]; exact decide_id _ _

private theorem view_budget (t : Tables) (id : String) :
    t.view.budget ⟨id⟩ = (t.budgets.find? fun b => b.row.val.id == id).map (·.value) :=
  find?_values t.budgets (fun b => Decidable.decide (b.id = ⟨id⟩)) (fun r => r.val.id == id)
    fun b _ => by
      rw [budgetOf_id b.decodes]
      by_cases h : b.row.val.id = id <;> simp [h]

private theorem view_evaluation_none (t : Tables) (id : String)
    (h : ¬(t.evaluations.any fun x => x.2.row.val.id == id) = true) :
    t.view.evaluation ⟨id⟩ = none := by
  rw [Store.evaluation_eq_none]
  intro sid e he hid
  rw [view_evaluationRows] at he
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he
  cases hxe
  have hrow : x.2.row.val.id = id :=
    congrArg EvaluationId.value ((header_fields x.2.decodes).1.symm.trans hid)
  exact h (List.any_eq_true.mpr ⟨x, mem_ordered.mp hx, beq_iff_eq.mpr hrow⟩)

/-- The evaluation the view finds under the identity of an `evaluations` row carries the
components and the verdicts of the identity. -/
private theorem view_evaluation_some (t : Tables)
    {x : String × Stored SelectEvaluations.Row Evaluation headerOfRow} (hx : x ∈ t.evaluations) :
    ∃ e, t.view.evaluation ⟨x.2.row.val.id⟩ = some e ∧
      e.components = t.wealths x.2.row.val.id ∧ e.verdicts = t.verdictsFor x.2.row.val.id := by
  have hmem : ((⟨x.1⟩ : StudyId), t.rebuilt x) ∈ t.view.evaluationRows := by
    rw [view_evaluationRows]
    exact List.mem_map.mpr ⟨x, mem_ordered.mpr hx, rfl⟩
  cases hfind : t.view.evaluationRows.find?
      fun r => Decidable.decide (r.2.id = ⟨x.2.row.val.id⟩) with
  | none =>
    exact absurd (decide_eq_true (header_fields x.2.decodes).1)
      (List.find?_eq_none.mp hfind _ hmem)
  | some r =>
    have hr := List.mem_of_find?_eq_some hfind
    have hrid : r.2.id = ⟨x.2.row.val.id⟩ := by simpa using List.find?_some hfind
    rw [view_evaluationRows] at hr
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hr
    have hyid : y.2.row.val.id = x.2.row.val.id :=
      congrArg EvaluationId.value ((header_fields y.2.decodes).1.symm.trans hrid)
    refine ⟨t.rebuilt y, ?_, ?_, ?_⟩
    · show Option.map _ (List.find? _ _) = _
      rw [hfind]
      rfl
    · rw [← hyid]
      rfl
    · rw [← hyid]
      rfl

private theorem header_rebuilt {x : Evaluation} (hc : x.components = []) (hv : x.verdicts = [])
    (hd : x.decision = Decision.ofLabel x.decision.toLabel []) (cs : List Rat)
    (vs : List Verdict) (f : List String) :
    Evaluation.header { x with
      components := cs, verdicts := vs, decision := Decision.ofLabel x.decision.toLabel f } = x := by
  cases x
  simp only at hc hv hd
  subst hc hv
  simp only [Evaluation.header, Decision.toLabel_ofLabel]
  rw [← hd]

private theorem header_erased {x : Evaluation} (hc : x.components = []) (hv : x.verdicts = [])
    (hd : x.decision = Decision.ofLabel x.decision.toLabel []) :
    Evaluation.erased { x with components := [], verdicts := [] } = x := by
  cases x
  simp only at hc hv hd
  subst hc hv
  simp only [Evaluation.erased]
  rw [← hd]

/-- The component rows of an evaluation a load decodes are indexed `0, 1, ...` in row order
and decode to its wealths. -/
private theorem componentsOf_ok {ev : String} {rows : List SelectEvaluationComponents.Row}
    {xs : List Rat} (h : componentsOf ev rows = .ok xs) :
    (rows.filter fun c => c.val.evaluationId == ev).mapM
        (fun c => natOf32 "evaluation_components" "component" c.val.component) =
      .ok (List.range (rows.filter fun c => c.val.evaluationId == ev).length) ∧
    (rows.filter fun c => c.val.evaluationId == ev).mapM
        (fun c => ratOf "evaluation_components" "wealth" c.val.wealthNumerator
          c.val.wealthDenominator) = .ok xs := by
  unfold componentsOf at h
  obtain ⟨indices, hindices, h⟩ := bind_ok.mp h
  dsimp only at h
  split at h
  · rename_i hrange
    rw [beq_iff_eq.mp hrange] at hindices
    exact ⟨hindices, h⟩
  · cases h

private theorem component_fields
    (s : Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow) :
    natOf32 "evaluation_components" "component" s.row.val.component = .ok s.value.1 ∧
      ratOf "evaluation_components" "wealth" s.row.val.wealthNumerator
        s.row.val.wealthDenominator = .ok s.value.2 := by
  have h : componentOfRow s.row = .ok s.value := s.decodes
  obtain ⟨i, hi, h⟩ := bind_ok.mp h
  obtain ⟨w, hw, h⟩ := bind_ok.mp h
  rw [← Except.ok.inj h]
  exact ⟨hi, hw⟩

/-- Component rows decode to their indices and to their wealths. -/
private theorem mapM_components
    (l : List (Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)) :
    (l.map (·.row)).mapM
        (fun c => natOf32 "evaluation_components" "component" c.val.component) =
      .ok (l.map (·.value.1)) ∧
    (l.map (·.row)).mapM
        (fun c => ratOf "evaluation_components" "wealth" c.val.wealthNumerator
          c.val.wealthDenominator) = .ok (l.map (·.value.2)) :=
  ⟨mapM_values _ _ l fun c _ => (component_fields c).1,
    mapM_values _ _ l fun c _ => (component_fields c).2⟩

/-- The sorted rows a join selects, filtered to a key the join keeps and the order respects,
are the sorted rows of the key. -/
private theorem filter_join {ρ α : Type} {decode : ρ → Except Store.Error α}
    {before : Stored ρ α decode → Stored ρ α decode → Bool} (q : ρ → Bool)
    (hq : ∀ a b, before a b = true → q b.row = q a.row)
    (l : List (Stored ρ α decode)) (join : Stored ρ α decode → Bool)
    (h : ∀ c ∈ l, q c.row = true → join c = true) :
    ((ordered before (l.filter join)).map (·.row)).filter q =
      (ordered before (l.filter fun c => q c.row)).map (·.row) := by
  rw [List.filter_map, ordered_filter (p := q ∘ fun c : Stored ρ α decode => c.row) hq,
    List.filter_filter]
  congr 2
  apply List.filter_congr
  intro c hc
  cases hq : q c.row with
  | false => simp [Function.comp, hq]
  | true => simp [Function.comp, hq, h c hc hq]

private theorem length_wealthsOf
    (rows : List (Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)) :
    (wealthsOf rows).length = rows.length := by
  unfold wealthsOf
  split
  · rw [List.length_map, length_ordered]
  · rw [List.length_map]

/-- A component whose index is the count of the rows is the last wealth. -/
private theorem wealthsOf_last
    {rows : List (Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)}
    {s : Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow}
    (hs : s.value.1 = rows.length) : wealthsOf (rows ++ [s]) = wealthsOf rows ++ [s.value.2] := by
  have hlen := length_ordered byComponent rows
  unfold wealthsOf
  by_cases hdense : (ordered byComponent rows).map (·.value.1) =
      List.range (ordered byComponent rows).length
  · have hord : ordered byComponent (rows ++ [s]) = ordered byComponent rows ++ [s] := by
      apply ordered_last
      intro y hy
      have hy' : y.value.1 ∈ (ordered byComponent rows).map (·.value.1) :=
        List.mem_map.mpr ⟨y, mem_ordered.mpr hy, rfl⟩
      rw [hdense, List.mem_range, hlen] at hy'
      show (_ && decide (s.value.1 < y.value.1)) = false
      rw [decide_eq_false (by omega), Bool.and_false]
    rw [hord, ite_eq_left hdense, ite_eq_left, List.map_append]
    · rfl
    · rw [List.map_append, hdense, List.length_append, hlen, List.length_singleton,
        List.range_succ, List.map_cons, List.map_nil, hs]
  · have hnot : ¬(ordered byComponent (rows ++ [s])).map (·.value.1) =
        List.range (ordered byComponent (rows ++ [s])).length := by
      intro hdense'
      rw [length_ordered, List.length_append, List.length_singleton] at hdense'
      by_cases hany : rows.any (byComponent s) = true
      · obtain ⟨y, hy, hsy⟩ := List.any_eq_true.mp hany
        have hlt : s.value.1 < y.value.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hsy).2
        have hy' : y.value.1 ∈ (ordered byComponent (rows ++ [s])).map (·.value.1) :=
          List.mem_map.mpr ⟨y, mem_ordered.mpr (List.mem_append_left _ hy), rfl⟩
        rw [hdense', List.mem_range] at hy'
        omega
      · have hall : ∀ y ∈ rows, byComponent s y = false := fun y hy =>
          Bool.eq_false_iff.mpr fun hsy => hany (List.any_eq_true.mpr ⟨y, hy, hsy⟩)
        rw [ordered_last hall, List.map_append, List.range_succ, List.map_cons, List.map_nil,
          hs] at hdense'
        exact hdense ((List.append_cancel_right hdense').trans (by rw [hlen]))
    rw [ite_eq_right hdense, ite_eq_right hnot, List.map_append]
    rfl

/-- A component whose index is the count of its evaluation's components is the last of the
evaluation's wealths. -/
private theorem wealths_last (t : Tables)
    (s : Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)
    (h : s.value.1 = (t.wealths s.row.val.evaluationId).length) :
    Tables.wealths { t with components := t.components ++ [s] } s.row.val.evaluationId =
      t.wealths s.row.val.evaluationId ++ [s.value.2] := by
  rw [Tables.wealths, length_wealthsOf] at h
  have hrows : ((t.components ++ [s]).filter fun c =>
      c.row.val.evaluationId == s.row.val.evaluationId) =
        (t.components.filter fun c => c.row.val.evaluationId == s.row.val.evaluationId) ++ [s] :=
    filter_snoc_pos _ (beq_self_eq_true _)
  show wealthsOf ((t.components ++ [s]).filter _) = _
  rw [hrows]
  exact wealthsOf_last h

private theorem wealths_other (t : Tables)
    (s : Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow) {id : String}
    (h : s.row.val.evaluationId ≠ id) :
    Tables.wealths { t with components := t.components ++ [s] } id = t.wealths id := by
  have hrows : ((t.components ++ [s]).filter fun c => c.row.val.evaluationId == id) =
      t.components.filter fun c => c.row.val.evaluationId == id :=
    filter_snoc_neg _ (beq_eq_false_iff_ne.mpr h)
  show wealthsOf ((t.components ++ [s]).filter _) = _
  rw [hrows]
  rfl

/-- A verdict with a condition name not before those of its evaluation's verdicts is the last
of the evaluation's verdicts. -/
private theorem verdictsFor_last (t : Tables) (s : Stored SelectVerdicts.Row Verdict verdictOfRow)
    (h : ∀ u ∈ t.verdictsFor s.row.val.evaluationId, u.name ≤ s.value.name) :
    Tables.verdictsFor { t with verdicts := t.verdicts ++ [s] } s.row.val.evaluationId =
      t.verdictsFor s.row.val.evaluationId ++ [s.value] := by
  have hrows : ((t.verdicts ++ [s]).filter fun v =>
      v.row.val.evaluationId == s.row.val.evaluationId) =
        (t.verdicts.filter fun v => v.row.val.evaluationId == s.row.val.evaluationId) ++ [s] :=
    filter_snoc_pos _ (beq_self_eq_true _)
  show (ordered byCondition ((t.verdicts ++ [s]).filter _)).map _ = _
  rw [hrows, ordered_last, List.map_append]
  · rfl
  · intro y hy
    have hmem : y.value ∈ t.verdictsFor s.row.val.evaluationId :=
      List.mem_map.mpr ⟨y, mem_ordered.mpr hy, rfl⟩
    show (_ && decide (s.value.name < y.value.name)) = false
    rw [decide_eq_false (h _ hmem), Bool.and_false]

private theorem verdictsFor_other (t : Tables) (s : Stored SelectVerdicts.Row Verdict verdictOfRow)
    {id : String} (h : s.row.val.evaluationId ≠ id) :
    Tables.verdictsFor { t with verdicts := t.verdicts ++ [s] } id = t.verdictsFor id := by
  have hrows : ((t.verdicts ++ [s]).filter fun v => v.row.val.evaluationId == id) =
      t.verdicts.filter fun v => v.row.val.evaluationId == id :=
    filter_snoc_neg _ (beq_eq_false_iff_ne.mpr h)
  show (ordered byCondition ((t.verdicts ++ [s]).filter _)).map _ = _
  rw [hrows]
  rfl

private theorem studyOfRow_marked {r r' : SelectStudy.Row} {x x' : Study} {e : String}
    (h : studyOfRow r = .ok x) (h' : studyOfRow r' = .ok x')
    (hr : r'.val = { r.val with status := .terminal, terminalEvaluation := some e }) :
    x' = { x with status := .terminal, terminalEvaluation := some ⟨e⟩ } := by
  unfold studyOfRow at h h'
  rw [hr] at h'
  obtain ⟨spec, hspec, h⟩ := bind_ok.mp h
  obtain ⟨d₁, hd₁, h⟩ := bind_ok.mp h
  obtain ⟨d₂, hd₂, h⟩ := bind_ok.mp h
  obtain ⟨spec', hspec', h'⟩ := bind_ok.mp h'
  obtain ⟨d₁', hd₁', h'⟩ := bind_ok.mp h'
  obtain ⟨d₂', hd₂', h'⟩ := bind_ok.mp h'
  cases hspec.symm.trans hspec'
  cases hd₁.symm.trans hd₁'
  cases hd₂.symm.trans hd₂'
  cases h
  cases h'
  rfl

private theorem mark_value {p : MarkTerminal.Params}
    {s s' : Stored SelectStudy.Row Study studyOfRow} (h : mark p s = .ok s') :
    s'.value = if s.value.id = ⟨p.id⟩ then
      { s.value with status := .terminal, terminalEvaluation := some ⟨p.terminalEvaluation⟩ }
    else s.value := by
  unfold mark at h
  have hid := studyOfRow_id s.decodes
  split at h
  · rename_i hp
    rw [ite_eq_left (by rw [hid]; exact congrArg StudyId.mk (beq_iff_eq.mp hp))]
    exact studyOfRow_marked s.decodes s'.decodes (stored_val h)
  · rename_i hp
    cases h
    rw [ite_eq_right (by
      rw [hid]
      exact fun hc => hp (beq_iff_eq.mpr (congrArg StudyId.value hc)))]

private theorem mapM_mark {p : MarkTerminal.Params} :
    ∀ {l l' : List (Stored SelectStudy.Row Study studyOfRow)}, l.mapM (mark p) = .ok l' →
      l'.map (·.value) = l.map fun s => if s.value.id = ⟨p.id⟩ then
        { s.value with status := .terminal, terminalEvaluation := some ⟨p.terminalEvaluation⟩ }
      else s.value := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases h
    rfl
  | cons s l ih =>
    intro l' h
    rw [List.mapM_cons] at h
    obtain ⟨s', hs', h⟩ := bind_ok.mp h
    obtain ⟨l'', hl'', h⟩ := bind_ok.mp h
    cases h
    rw [List.map_cons, List.map_cons, mark_value hs', ih hl'']

private theorem rows_erased_evaluation (t : Tables) (sid : String)
    (s : Stored SelectEvaluations.Row Evaluation headerOfRow)
    (hw : t.wealths s.row.val.id = []) (hvs : t.verdictsFor s.row.val.id = [])
    (hprefix : ∀ e ∈ t.view.evaluations ⟨sid⟩, e.prefixLength < s.value.prefixLength) :
    (Tables.rows { t with evaluations := t.evaluations ++ [(sid, s)] }).erased =
      { t.rows.erased with
        evaluationRows := t.rows.erased.evaluationRows ++ [(⟨sid⟩, s.value)] } := by
  obtain ⟨-, hc, hv, hd⟩ := header_fields s.decodes
  have hord := evaluation_last t sid s hprefix
  have hlast : Evaluation.erased
      (Tables.evaluation { t with evaluations := t.evaluations ++ [(sid, s)] } (sid, s)) =
        s.value := by
    show Evaluation.erased { s.value with
      components := t.wealths s.row.val.id, verdicts := t.verdictsFor s.row.val.id } = s.value
    rw [hw, hvs]
    exact header_erased hc hv hd
  simp only [Tables.rows, Store.erased, hord, List.map_append, List.map_cons, List.map_nil, hlast]
  rfl

private theorem rows_erased_component (t : Tables)
    (s : Stored SelectEvaluationComponents.Row (Nat × Rat) componentOfRow)
    (hcount : ∀ x ∈ t.evaluations, s.row.val.evaluationId = x.2.row.val.id →
      s.value.1 = (t.wealths s.row.val.evaluationId).length) :
    (Tables.rows { t with components := t.components ++ [s] }).erased =
      t.rows.erased.mapEvaluation ⟨s.row.val.evaluationId⟩ fun e =>
        { e with components := e.components ++ [s.value.2] } := by
  simp only [Tables.rows, Store.erased, Store.mapEvaluation, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hid := (header_fields x.2.decodes).1
  by_cases hxs : s.row.val.evaluationId = x.2.row.val.id
  · have hw := wealths_last t s (hcount x (mem_ordered.mp hx) hxs)
    rw [hxs] at hw
    simp [Tables.evaluation, Tables.verdictsFor, Evaluation.erased, hid, hxs, hw]
  · have hw := wealths_other t s hxs
    simp [Tables.evaluation, Tables.verdictsFor, Evaluation.erased, hid, hw, Ne.symm hxs]

private theorem rows_erased_verdict (t : Tables)
    (s : Stored SelectVerdicts.Row Verdict verdictOfRow)
    (hname : ∀ x ∈ t.evaluations, s.row.val.evaluationId = x.2.row.val.id →
      ∀ u ∈ t.verdictsFor s.row.val.evaluationId, u.name ≤ s.value.name) :
    (Tables.rows { t with verdicts := t.verdicts ++ [s] }).erased =
      t.rows.erased.mapEvaluation ⟨s.row.val.evaluationId⟩ fun e =>
        { e with verdicts := e.verdicts ++ [s.value] } := by
  simp only [Tables.rows, Store.erased, Store.mapEvaluation, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hid := (header_fields x.2.decodes).1
  by_cases hxs : s.row.val.evaluationId = x.2.row.val.id
  · have hv := verdictsFor_last t s (hname x (mem_ordered.mp hx) hxs)
    rw [hxs] at hv
    simp [Tables.evaluation, Tables.wealths, Evaluation.erased, hid, hxs, hv]
  · have hv := verdictsFor_other t s hxs
    simp [Tables.evaluation, Tables.wealths, Evaluation.erased, hid, hv, Ne.symm hxs]

private theorem storage_view : storage.view = Tables.view := rfl

private theorem insert_run {δ α : Type} {valid : δ → Prop} [DecidablePred valid]
    {decode : { d // valid d } → Except Store.Error α} {data : δ}
    {add : Stored { d // valid d } α decode → Tables → Tables} {t t' : Tables}
    {c : Pgx.Typed.CommandResult} (h : storage.Runs (insert decode data add) t (.ok c) t') :
    ∃ s, stored decode data = .ok s ∧ t' = add s t :=
  insert_ok h

/-- The emulator meets the contract of a backend of checked queries. -/
private theorem contract : SqlContract storage backend where
  runPure := fun a (t : Tables) r (t' : Tables) h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, rfl⟩
  runBind := fun x f (t : Tables) r (t' : Tables) h => by
    have h : (match x t with
      | (.ok a, t₁) => f a t₁
      | (.error e, t₁) => (.error e, t₁)) = (r, t') := h
    cases hx : x t with
    | mk res t₁ =>
      rw [hx] at h
      cases res with
      | ok a => exact Or.inl ⟨a, t₁, hx, h⟩
      | error e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨e, hx, rfl⟩
  runThrow := fun e (t : Tables) r (t' : Tables) h a hr => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    cases hr
  runDraw := fun (t : Tables) r (t' : Tables) h => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rfl
  snapshot := fun body (t : Tables) r (t' : Tables) h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, fun a ha => ⟨(), (body () t).2, Prod.ext ha rfl⟩⟩
  commit := fun body (t : Tables) r (t' : Tables) h => by
    have h : (match body () t with
      | (.ok a, t₁) => (.ok a, t₁)
      | (.error e, _) => (.error e, t)) = (r, t') := h
    cases hb : body () t with
    | mk res t₁ =>
      rw [hb] at h
      cases res with
      | ok a =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨(), a, hb, fun b hb' => (Except.ok.inj hb').symm⟩
      | error e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inl ⟨rfl, (fun a ha => nomatch ha)⟩
  selectStudy := fun _ p (t : Tables) row (t' : Tables) h => by
    obtain ⟨hrow, rfl⟩ := Prod.mk.inj h
    replace hrow : (t.studies.find? fun s => s.row.val.id == p.id).map (·.row) = row :=
      Except.ok.inj hrow
    have hv := view_study t p.id
    cases hf : t.studies.find? (fun s => s.row.val.id == p.id) with
    | none =>
      rw [hf] at hrow hv
      subst hrow
      exact ⟨rfl, hv⟩
    | some s =>
      rw [hf] at hrow hv
      subst hrow
      exact ⟨rfl, fun x hx => by
        cases (s.decodes.symm.trans hx : Except.ok s.value = Except.ok x)
        exact hv⟩
  lockStudy := fun _ p (t : Tables) row (t' : Tables) h => by
    obtain ⟨hrow, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrow
    refine ⟨rfl, ?_⟩
    show _ = (t.view.study ⟨p.id⟩).isSome
    rw [view_study, Option.isSome_map, Option.isSome_map]
  selectEnrollments := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun xs hxs => ?_⟩
    have hxs : ((ordered byOrdinal (t.enrollments.filter fun x => x.1 == p.studyId)).map
        fun x => x.2.row).mapM enrollmentOfRow = .ok xs := hxs
    rw [mapM_rows₂] at hxs
    cases hxs
    exact (view_enrollments t p.studyId).symm
  selectScores := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun xs hxs => ?_⟩
    have hxs : ((t.scores.filter fun x => x.1 == p.studyId).map fun x => x.2.row).mapM
        scoreOfRow = .ok xs := hxs
    rw [mapM_rows₂] at hxs
    cases hxs
    exact List.Perm.of_eq (rowsOf_map (·.2.value) (·.1) t.scores p.studyId).symm
  selectAdmissions := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun xs hxs => ?_⟩
    have hxs : ((ordered byPosition (t.admissions.filter fun x => x.1 == p.studyId)).map
        fun x => x.2.row).mapM admissionOfRow = .ok xs := hxs
    rw [mapM_rows₂] at hxs
    cases hxs
    exact (view_admissions t p.studyId).symm
  selectExclusions := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, List.Perm.of_eq ?_⟩
    show ((t.exclusions.filter fun x => x.1 == p.studyId).map (·.2)).map exclusionOfRow = _
    rw [List.map_map]
    exact (rowsOf_map (fun x => exclusionOfRow x.2) (·.1) t.exclusions p.studyId).symm
  selectEvaluations := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun xs hxs => ?_⟩
    have hxs : ((ordered byPrefix (t.evaluations.filter fun x => x.1 == p.studyId)).map
        fun x => x.2.row).mapM headerOfRow = .ok xs := hxs
    rw [mapM_rows₂] at hxs
    cases hxs
    show _ = (t.view.evaluations ⟨p.studyId⟩).map Evaluation.header
    rw [view_evaluations, List.map_map]
    apply List.map_congr_left
    intro x _
    obtain ⟨-, hc, hv, hd⟩ := header_fields x.2.decodes
    exact (header_rebuilt hc hv hd _ _ _).symm
  selectEvaluationComponents := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun e he xs hxs => ?_⟩
    have he : e ∈ t.view.evaluations ⟨p.studyId⟩ := he
    rw [view_evaluations] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨hxt, hxp⟩ := List.mem_filter.mp (mem_ordered.mp hx)
    have hid : (t.rebuilt x).id.value = x.2.row.val.id :=
      congrArg EvaluationId.value (header_fields x.2.decodes).1
    rw [hid] at hxs
    obtain ⟨hindices, hxs⟩ := componentsOf_ok hxs
    have hjoin := filter_join (before := byComponent)
      (fun r => r.val.evaluationId == x.2.row.val.id)
      (fun a b hab => congrArg (· == x.2.row.val.id)
        (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hab).1).symm)
      t.components (fun c => t.evaluations.any fun x =>
        x.1 == p.studyId && x.2.row.val.id == c.row.val.evaluationId)
      (fun c _ hc => List.any_eq_true.mpr ⟨x, hxt, Bool.and_eq_true_iff.mpr
        ⟨hxp, beq_iff_eq.mpr (beq_iff_eq.mp hc).symm⟩⟩)
    rw [show (List.toArray _).toList = _ from rfl, hjoin] at hindices hxs
    rw [(mapM_components _).1, List.length_map] at hindices
    rw [(mapM_components _).2] at hxs
    cases hxs
    exact (ite_eq_left (Except.ok.inj hindices)).symm
  selectVerdicts := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun r hr => ?_, fun e he xs hxs => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp
        (hr : r ∈ (ordered byCondition (t.verdicts.filter fun v => t.evaluations.any fun x =>
          x.1 == p.studyId && x.2.row.val.id == v.row.val.evaluationId)).map (·.row))
      obtain ⟨x, hx, hxv⟩ := List.any_eq_true.mp (List.mem_filter.mp (mem_ordered.mp hv)).2
      rw [Bool.and_eq_true_iff] at hxv
      refine ⟨t.rebuilt x, ?_, ?_⟩
      · show t.rebuilt x ∈ t.view.evaluations ⟨p.studyId⟩
        rw [view_evaluations]
        exact List.mem_map.mpr ⟨x, mem_ordered.mpr (List.mem_filter.mpr ⟨hx, hxv.1⟩), rfl⟩
      · exact (congrArg EvaluationId.value (header_fields x.2.decodes).1).trans
          (beq_iff_eq.mp hxv.2)
    · have he : e ∈ t.view.evaluations ⟨p.studyId⟩ := he
      rw [view_evaluations] at he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      obtain ⟨hxt, hxp⟩ := List.mem_filter.mp (mem_ordered.mp hx)
      have hid : (t.rebuilt x).id.value = x.2.row.val.id :=
        congrArg EvaluationId.value (header_fields x.2.decodes).1
      rw [hid] at hxs
      unfold verdictsOf at hxs
      rw [show (List.toArray _).toList = _ from rfl,
        filter_join (before := byCondition) (fun r => r.val.evaluationId == x.2.row.val.id)
          (fun a b hab => congrArg (· == x.2.row.val.id)
            (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hab).1).symm)
          t.verdicts _ (fun c _ hc => List.any_eq_true.mpr ⟨x, hxt, Bool.and_eq_true_iff.mpr
            ⟨hxp, beq_iff_eq.mpr (beq_iff_eq.mp hc).symm⟩⟩),
        mapM_rows] at hxs
      exact (Except.ok.inj hxs).symm
  selectBudget := fun _ p (t : Tables) row (t' : Tables) h => by
    obtain ⟨hrow, rfl⟩ := Prod.mk.inj h
    replace hrow : (t.budgets.find? fun b => b.row.val.id == p.id).map (·.row) = row :=
      Except.ok.inj hrow
    have hv := view_budget t p.id
    cases hf : t.budgets.find? (fun b => b.row.val.id == p.id) with
    | none =>
      rw [hf] at hrow hv
      subst hrow
      exact ⟨rfl, hv⟩
    | some s =>
      rw [hf] at hrow hv
      subst hrow
      exact ⟨rfl, fun x hx => by
        cases (s.decodes.symm.trans hx : Except.ok s.value = Except.ok x)
        exact hv⟩
  lockBudget := fun _ p (t : Tables) row (t' : Tables) h => by
    obtain ⟨hrow, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrow
    refine ⟨rfl, ?_⟩
    show _ = (t.view.budget ⟨p.id⟩).isSome
    rw [view_budget, Option.isSome_map, Option.isSome_map]
  selectAccountCharges := fun _ p (t : Tables) rows (t' : Tables) h => by
    obtain ⟨hrows, rfl⟩ := Prod.mk.inj h
    cases Except.ok.inj hrows
    refine ⟨rfl, fun xs hxs => ?_⟩
    have hxs : ((t.charges.filter fun c => c.row.val.accountId == p.accountId).map
        fun c => c.row).mapM chargeOfRow = .ok xs := hxs
    rw [mapM_rows] at hxs
    cases hxs
    refine List.Perm.of_eq ?_
    show _ = (t.charges.map (·.value)).filter _
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c _
    rw [Function.comp, (chargeOf_ids c.decodes).1]
    by_cases hc : c.row.val.accountId = p.accountId <;> simp [hc]
  selectEvaluationId := fun _ p (t : Tables) row (t' : Tables) h => by
    obtain ⟨hrow, rfl⟩ := Prod.mk.inj h
    replace hrow := Except.ok.inj hrow
    refine ⟨rfl, fun hnone => view_evaluation_none t p.id fun hany => ?_⟩
    rw [hnone] at hrow
    obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
    exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp hrow) x hx hxp
  insertStudy := fun _ p (t : Tables) c (t' : Tables) h htag => by
    have h : (if (t.studies.any fun s => s.row.val.id == p.id) = true then
        (Except.ok ⟨"INSERT 0 0"⟩, t)
      else insert studyOfRow
        ⟨p.id, p.specification, p.specificationDigest, p.scoreDigest, .active, none⟩
        (fun s t => { t with studies := t.studies ++ [s] }) t) = (.ok c, t') := h
    split at h
    · cases Except.ok.inj (Prod.mk.inj h).1
      exact absurd htag (by decide)
    · rename_i hany
      obtain ⟨s, hs, rfl⟩ := insert_ok h
      refine ⟨?_, fun row x hrow hx => ?_⟩
      · show t.view.study ⟨p.id⟩ = none
        rw [view_study, Option.map_eq_none_iff, List.find?_eq_none]
        exact fun x hx hxp => hany (List.any_eq_true.mpr ⟨x, hx, hxp⟩)
      · cases stored_eq hs hrow hx
        have hid : s.value.id = ⟨p.id⟩ := by rw [studyOfRow_id s.decodes, stored_val hs]
        rw [show ({ s.value with id := storage.key ⟨p.id⟩ } : Study) = s.value by rw [← hid]; rfl]
        simp only [storage_view, view_erased]
        simp only [Tables.rows, Store.erased, List.map_append, List.map_cons, List.map_nil]
        rfl
  insertCharge := fun _ p (t : Tables) c (t' : Tables) h x hx => by
    obtain ⟨s, hs, rfl⟩ := insert_run h
    have hdec : chargeOf p.accountId p.studyId p.alphaNumerator p.alphaDenominator =
        .ok s.value := by
      have hd : chargeOfRow s.row = .ok s.value := s.decodes
      rw [chargeOfRow, stored_val hs] at hd
      exact hd
    cases Except.ok.inj (hx.symm.trans hdec)
    rw [show ({ s.value with study := storage.key ⟨p.studyId⟩ } : ErrorBudgetCharge) = s.value by
      rw [← (chargeOf_ids hdec).2]; rfl]
    simp only [storage_view, view_erased]
    simp only [Tables.rows, Store.erased, List.map_append, List.map_cons, List.map_nil]
    rfl
  insertEnrollment := fun _ p (t : Tables) c (t' : Tables) h row x hrow hx hlast => by
    obtain ⟨s, hs, rfl⟩ := insert_run h
    cases stored_eq hs hrow hx
    simp only [storage_view, view_erased]
    simp only [Tables.rows, Store.erased, enrollment_last t p.studyId s hlast, List.map_append,
      List.map_cons, List.map_nil]
    rfl
  insertScore := fun _ p (t : Tables) c (t' : Tables) h row x hrow hx => by
    obtain ⟨s, hs, rfl⟩ := insert_run h
    cases stored_eq hs hrow hx
    simp only [storage_view, view_erased]
    simp only [Tables.rows, Store.erased, List.map_append, List.map_cons, List.map_nil]
    rfl
  insertAdmission := fun _ p (t : Tables) c (t' : Tables) h row x hrow hx hlast => by
    obtain ⟨s, hs, rfl⟩ := insert_run h
    cases stored_eq hs hrow hx
    simp only [storage_view, view_erased]
    simp only [Tables.rows, Store.erased, admission_last t p.studyId s hlast, List.map_append,
      List.map_cons, List.map_nil]
    rfl
  insertExclusion := fun _ p (t : Tables) c (t' : Tables) h => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp only [storage_view, view_erased]
    simp only [Tables.rows, Store.erased, List.map_append, List.map_cons, List.map_nil]
    rfl
  insertEvaluation := fun _ p (t : Tables) c (t' : Tables) h htag => by
    have h : (if (t.evaluations.any fun x => x.2.row.val.id == p.id) = true then
        (Except.ok ⟨"INSERT 0 0"⟩, t)
      else if ((t.components.any fun c => c.row.val.evaluationId == p.id) ||
          (t.verdicts.any fun v => v.row.val.evaluationId == p.id)) = true then
        (.error (.writeRefused "insert_evaluation"), t)
      else insert headerOfRow (evaluationData p)
        (fun s t => { t with evaluations := t.evaluations ++ [(p.studyId, s)] }) t) =
        (.ok c, t') := h
    split at h
    · cases Except.ok.inj (Prod.mk.inj h).1
      exact absurd htag (by decide)
    · rename_i hany
      split at h
      · cases (Prod.mk.inj h).1
      · rename_i horphan
        obtain ⟨s, hs, rfl⟩ := insert_ok h
        refine ⟨view_evaluation_none t p.id hany, fun row x hrow hx hlast => ?_⟩
        cases stored_eq hs hrow hx
        have hrowid : s.row.val.id = p.id := by rw [stored_val hs]; rfl
        have hid : s.value.id = ⟨p.id⟩ := by rw [(header_fields s.decodes).1, hrowid]
        rw [Bool.or_eq_true, not_or] at horphan
        have hw : t.wealths s.row.val.id = [] := by
          rw [hrowid]
          exact List.eq_nil_of_length_eq_zero ((length_wealthsOf _).trans
            (List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun c hc hcp =>
              horphan.1 (List.any_eq_true.mpr ⟨c, hc, hcp⟩))))
        have hvs : t.verdictsFor s.row.val.id = [] := by
          rw [hrowid]
          exact List.map_eq_nil_iff.mpr (List.eq_nil_of_length_eq_zero
            ((length_ordered _ _).trans (List.length_eq_zero_iff.mpr
              (List.filter_eq_nil_iff.mpr fun v hv hvp =>
                horphan.2 (List.any_eq_true.mpr ⟨v, hv, hvp⟩)))))
        rw [show ({ s.value with id := storage.evaluationKey ⟨p.id⟩ } : Evaluation) = s.value by
          rw [← hid]; rfl]
        simp only [storage_view, view_erased]
        exact rows_erased_evaluation t p.studyId s hw hvs hlast
  insertEvaluationComponent := fun _ p (t : Tables) c (t' : Tables) h w hw hlast => by
    obtain ⟨s, hs, rfl⟩ := insert_run h
    have hval := stored_val hs
    obtain ⟨hindex, hwealth⟩ := component_fields s
    rw [hval] at hindex hwealth
    cases Except.ok.inj (hw.symm.trans hwealth)
    have hcount : ∀ x ∈ t.evaluations, s.row.val.evaluationId = x.2.row.val.id →
        s.value.1 = (t.wealths s.row.val.evaluationId).length := by
      intro x hx hxs
      obtain ⟨e, he, hcomponents, -⟩ := view_evaluation_some t hx
      rw [← hxs] at he hcomponents
      rw [hval] at he
      rw [← hcomponents]
      exact Except.ok.inj (hindex.symm.trans (hlast e he))
    simp only [storage_view, view_erased]
    rw [rows_erased_component t s hcount, hval]
    rfl
  insertVerdict := fun _ p (t : Tables) c (t' : Tables) h v hv hlast => by
    have h : (match hd : verdictOfRow (verdictRow p) with
      | .ok v => (Except.ok ⟨"INSERT 0 1"⟩,
          { t with verdicts := t.verdicts ++ [⟨verdictRow p, v, hd⟩] })
      | .error e => (.error e, t)) = (.ok c, t') := h
    split at h
    · rename_i v' hd
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      cases Except.ok.inj (hv.symm.trans hd)
      simp only [storage_view, view_erased]
      rw [rows_erased_verdict t ⟨verdictRow p, v, hd⟩ fun x hx hxs u hu => by
        obtain ⟨e, he, -, hverdicts⟩ := view_evaluation_some t hx
        rw [← hxs] at he hverdicts
        exact hlast e he u (hverdicts ▸ hu)]
      rfl
    · cases (Prod.mk.inj h).1
  markTerminal := fun _ p (t : Tables) c (t' : Tables) h htag => by
    have h : (if (t.studies.any fun s => s.row.val.id == p.id && s.row.val.status == .active &&
          s.row.val.terminalEvaluation.isNone) = true then
        match t.studies.mapM (mark p) with
        | .ok studies => (Except.ok ⟨"UPDATE 1"⟩, { t with studies := studies })
        | .error e => (.error e, t)
      else (.ok ⟨"UPDATE 0"⟩, t)) = (.ok c, t') := h
    split at h
    · split at h
      · rename_i studies hstudies
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        simp only [storage_view, view_erased]
        simp only [Tables.rows, Store.erased, Store.markTerminal, mapM_mark hstudies, List.map_map]
        rfl
      · cases (Prod.mk.inj h).1
    · cases Except.ok.inj (Prod.mk.inj h).1
      exact absurd htag (by decide)
  keyFixed := fun _ _ _ => rfl
  keyDrawn := fun _ _ _ => rfl
  rebuilt := fun (t : Tables) => rebuild_rebuilt t.rows

/-- Under the contract the runtime over the emulator is sound. -/
example {Outcome : Type} (host : Host Outcome) :
    Storage.Sound (m := SqlRuntime backend host) storage host :=
  contract.sound host

/-- The tables of the given budgets and no other row. -/
def tables (budgets : List ErrorBudget) : Except Store.Error Tables := do
  let rows ← budgets.mapM fun b =>
    let p := budgetParams b
    stored budgetOfRow ⟨p.id, p.boundNumerator, p.boundDenominator⟩
  pure ⟨[], [], [], [], [], [], [], [], rows, [], 0⟩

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
