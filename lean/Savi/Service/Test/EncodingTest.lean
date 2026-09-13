import Savi.Service.Encoding
import Savi.Service.Calls
import Test.Scripts

/-!
Tests of the service encoding on exact rationals: every value of the seven
calls through its text form (`Lean.Json.compress` then `Lean.Json.parse`) on
concrete values, every fixture specification included; the exact text of a
rational, of a digest, of an enrollment, of a vetoed decision and of the
empty response; the rejection of malformed input (a zero or negative
denominator, a numerator that is not decimal digits, a rational whose parts
are numbers, a digest of the wrong length or with a character outside the
hexadecimal digits, a natural number with a fraction or a sign, a ticket at
`2^53`, an unknown design, arm, status, decision, scope or call name, a
missing field, a value of the wrong kind, text that is not JSON); the
acceptances the decoders make (either case of hexadecimal, an unreduced
pair, leading zeros, a negative zero, an exponent the parser normalizes, a
duplicated key, an unread key); and the dispatch through the in-memory
runtime: the refusal of a predictable stake policy at `Register` with
nothing registered, constant-grid admission boundaries with a runtime that
counts registration calls, the refusal of a foreign value digest at `Score` with
nothing scored, the scored study driven through requests against the
runtime's own program, and a refusal of the runtime raised in its monad.
Every failure is printed and the process exits nonzero.
-/

open Savi Savi.Service Savi.Store.Json Savi.Service.Json Savi.Scripts
open Lean (Json)

/-- Runs checks while accumulating the names of the failed ones. -/
abbrev Check := StateT (Array String) IO

/-- Records `name` as failed unless `ok`. -/
def check (name : String) (ok : Bool) : Check Unit :=
  unless ok do modify (·.push name)

/-- Records `name` as failed unless `actual` equals `expected`. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : Check Unit :=
  unless actual == expected do
    modify (·.push s!"{name}: expected {repr expected}, got {repr actual}")

instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- A value through its text: encoded, compressed, parsed and decoded. -/
def throughText {α : Type} (enc : α → Json) (dec : Json → Except String α) (x : α) :
    Except String α :=
  Json.parse (enc x).compress >>= dec

/-- Checks that a value survives its text. -/
def roundTrip {α : Type} [BEq α] [Repr α] (name : String) (enc : α → Json)
    (dec : Json → Except String α) (x : α) : Check Unit :=
  checkEq name (throughText enc dec x) (.ok x)

/-- Whether a decoding is a refusal. -/
def refused {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

/-- The JSON of a text that parses, or `null`. -/
def json (t : String) : Json := (Json.parse t).toOption.getD .null

/-- `n` copies of a character. -/
def repeated (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- Whether a text contains another. -/
def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

/-! ### Fixtures -/

/-- An enrollment without an arm. -/
def en1 : Enrollment := ⟨0, unit "u1", ⟨1003, by decide⟩, true, none, none⟩

/-- An enrollment with an arm and a propensity on the ticket grid. -/
def en2 : Enrollment :=
  ⟨1, unit "u2", ⟨0, by decide⟩, false, some .candidate,
   some (6004799503160661 / 9007199254740992)⟩

/-- An evaluation rejecting the null. -/
def eval1 : Evaluation :=
  ⟨⟨"e1"⟩, 2, digest0, [3, 15 / 8], 39 / 16, holds, .rejectNull, runtimeDigest⟩

/-- A vetoed evaluation with a negative component. -/
def eval2 : Evaluation := ⟨⟨"e2"⟩, 1, digest1, [-3 / 7], -3 / 7, fails, .vetoed ["c1", "c2"], digest0⟩

/-- An active study. -/
def study1 : Study := Study.registered ⟨"s1"⟩ scoredSpec

/-- A terminal study. -/
def study2 : Study := { study1 with status := .terminal, terminalEvaluation := some ⟨"e1"⟩ }

/-- A study with every relation populated. -/
def view1 : StudyView :=
  ⟨study2, [en1, en2], [⟨unit "u1", none, 2, true⟩, ⟨unit "u2", some .baseline, -3 / 7, false⟩],
   [⟨0, unit "u1"⟩, ⟨1, unit "u2"⟩], [⟨unit "u3", "late"⟩], [eval1, eval2]⟩

/-- A refusal. -/
def err1 : Savi.Service.Error := ⟨"unknownStudy", "no study with this identity is registered"⟩

/-- The seven requests. -/
def requests : List Request :=
  [.register ⟨scoredSpec⟩, .enroll ⟨⟨"s1"⟩, unit "u1", late⟩,
   .score ⟨⟨"s1"⟩, unit "u1", some .candidate, -3 / 7, digest1⟩, .admit ⟨⟨"s1"⟩, unit "u1"⟩,
   .evaluate ⟨⟨"s1"⟩, holds⟩, .resume ⟨⟨"s1"⟩⟩, .read ⟨⟨"s1"⟩⟩]

/-- The seven responses and a refusal. -/
def responses : List Response :=
  [.register ⟨⟨"s1"⟩⟩, .enroll ⟨en2⟩, .score ⟨⟩, .admit ⟨some "late"⟩, .evaluate ⟨eval1⟩,
   .resume ⟨eval2⟩, .read ⟨view1⟩, .refused err1]

/-! ### Round trips through text -/

def roundTripTests : Check Unit := do
  for s in specs do
    roundTrip s!"specification {(encodeStudySpec s).compress.take 60}" encodeStudySpec decodeStudySpec s
  roundTrip "enrollment without an arm" encodeEnrollment decodeEnrollment en1
  roundTrip "enrollment with an arm" encodeEnrollment decodeEnrollment en2
  roundTrip "verdict holding" encodeVerdict decodeVerdict ⟨"c1", true, digest0⟩
  roundTrip "verdict failing" encodeVerdict decodeVerdict ⟨"c1", false, digest1⟩
  roundTrip "decision continue" encodeDecision decodeDecision .continue
  roundTrip "decision rejectNull" encodeDecision decodeDecision .rejectNull
  roundTrip "decision exhausted" encodeDecision decodeDecision .exhausted
  roundTrip "decision vetoed" encodeDecision decodeDecision (.vetoed ["c1", "c2"])
  roundTrip "evaluation rejecting" encodeEvaluation decodeEvaluation eval1
  roundTrip "evaluation vetoed" encodeEvaluation decodeEvaluation eval2
  roundTrip "rational negative" encodeRat decodeRat (-3 / 7)
  roundTrip "study active" encodeStudy decodeStudy study1
  roundTrip "study terminal" encodeStudy decodeStudy study2
  roundTrip "study view" encodeStudyView decodeStudyView view1
  roundTrip "error" Savi.Service.Error.toJson Savi.Service.Error.fromJson? err1
  roundTrip "enrollment data" encodeEnrollmentData decodeEnrollmentData late
  roundTrip "ticket" encodeTicket decodeTicket ⟨9007199254740991, by decide⟩
  roundTrip "RegisterRequest" RegisterRequest.toJson RegisterRequest.fromJson? ⟨budgetSpec⟩
  roundTrip "EnrollRequest" EnrollRequest.toJson EnrollRequest.fromJson? ⟨⟨"s1"⟩, unit "u1", late⟩
  roundTrip "ScoreRequest" ScoreRequest.toJson ScoreRequest.fromJson?
    ⟨⟨"s1"⟩, unit "u1", some .candidate, -3 / 7, digest1⟩
  roundTrip "ScoreRequest without an arm" ScoreRequest.toJson ScoreRequest.fromJson?
    ⟨⟨"s1"⟩, unit "u1", none, 5, digest0⟩
  roundTrip "AdmitRequest" AdmitRequest.toJson AdmitRequest.fromJson? ⟨⟨"s1"⟩, unit "u1"⟩
  roundTrip "EvaluateRequest" EvaluateRequest.toJson EvaluateRequest.fromJson? ⟨⟨"s1"⟩, holds⟩
  roundTrip "ResumeRequest" ResumeRequest.toJson ResumeRequest.fromJson? ⟨⟨"s1"⟩⟩
  roundTrip "ReadRequest" ReadRequest.toJson ReadRequest.fromJson? ⟨⟨"s1"⟩⟩
  roundTrip "RegisterResponse" RegisterResponse.toJson RegisterResponse.fromJson? ⟨⟨"s1"⟩⟩
  roundTrip "EnrollResponse" EnrollResponse.toJson EnrollResponse.fromJson? ⟨en2⟩
  roundTrip "ScoreResponse" ScoreResponse.toJson ScoreResponse.fromJson? ⟨⟩
  roundTrip "AdmitResponse admitted" AdmitResponse.toJson AdmitResponse.fromJson? ⟨none⟩
  roundTrip "AdmitResponse excluded" AdmitResponse.toJson AdmitResponse.fromJson? ⟨some "late"⟩
  roundTrip "EvaluateResponse" EvaluateResponse.toJson EvaluateResponse.fromJson? ⟨eval1⟩
  roundTrip "ResumeResponse" ResumeResponse.toJson ResumeResponse.fromJson? ⟨eval2⟩
  roundTrip "ReadResponse" ReadResponse.toJson ReadResponse.fromJson? ⟨view1⟩
  for r in requests do
    checkEq s!"tagged request {r.call.name}" (Request.ofText? r.toText) (.ok r)
    checkEq s!"untagged request {r.call.name}" (Request.ofCall? r.call (json r.untagged.compress))
      (.ok r)
  for r in responses do
    checkEq s!"tagged response {r.tag}" (Response.ofText? r.toText) (.ok r)
  for c in Call.all do
    checkEq s!"call name {c.name}" (Call.ofName? c.name) (some c)

/-! ### Exact text -/

def textTests : Check Unit := do
  checkEq "text: rational" (encodeRat (-3 / 7)).compress "{\"den\":\"7\",\"num\":\"-3\"}"
  checkEq "text: digest" (encodeDigest digest1).compress
    ("\"" ++ String.join (List.replicate 32 "01") ++ "\"")
  let hex := (encodeDigest runtimeDigest).compress
  check "text: digest is 64 lowercase hexadecimal digits"
    (hex.length = 66 && hex.all fun c => c.isDigit || (c.isLower && c.toNat ≤ 'f'.toNat) || c = '"')
  checkEq "text: score response" (ScoreResponse.toJson ⟨⟩).compress "{}"
  checkEq "text: enrollment" (encodeEnrollment en1).compress
    "{\"arm\":null,\"ordinal\":0,\"propensity\":null,\"selected\":true,\"ticket\":1003,\"unit\":\"u1\"}"
  checkEq "text: vetoed" (encodeDecision (.vetoed ["c1"])).compress "{\"vetoed\":[\"c1\"]}"
  checkEq "text: tagged request" (Request.toText (.admit ⟨⟨"s1"⟩, unit "u1"⟩))
    "{\"admit\":{\"study\":\"s1\",\"unit\":\"u1\"}}"
  checkEq "text: refusal" (Response.toText (.refused err1))
    "{\"refused\":{\"code\":\"unknownStudy\",\"message\":\"no study with this identity is registered\"}}"
  check "text: evidence" (contains (encodeEvaluation eval1).compress "\"evidence\":{\"den\":\"16\",\"num\":\"39\"}")

/-! ### Rejections and acceptances -/

def rejectionTests : Check Unit := do
  check "reject: zero denominator" (refused (decodeRat (json "{\"num\":\"1\",\"den\":\"0\"}")))
  check "reject: negative denominator" (refused (decodeRat (json "{\"num\":\"1\",\"den\":\"-7\"}")))
  check "reject: numerator with a plus sign" (refused (decodeRat (json "{\"num\":\"+3\",\"den\":\"7\"}")))
  check "reject: numerator with a space" (refused (decodeRat (json "{\"num\":\" 3\",\"den\":\"7\"}")))
  check "reject: numerator with an exponent" (refused (decodeRat (json "{\"num\":\"1e3\",\"den\":\"7\"}")))
  check "reject: empty numerator" (refused (decodeRat (json "{\"num\":\"\",\"den\":\"7\"}")))
  check "reject: bare minus" (refused (decodeRat (json "{\"num\":\"-\",\"den\":\"7\"}")))
  check "reject: numerator as a number" (refused (decodeRat (json "{\"num\":3,\"den\":\"7\"}")))
  check "reject: denominator as a number" (refused (decodeRat (json "{\"num\":\"3\",\"den\":7}")))
  check "reject: missing denominator" (refused (decodeRat (json "{\"num\":\"3\"}")))
  check "reject: digest of 62 digits" (refused (decodeDigest (.str (repeated 62 'a'))))
  check "reject: digest of 63 digits" (refused (decodeDigest (.str (repeated 63 'a'))))
  check "reject: digest of 65 digits" (refused (decodeDigest (.str (repeated 65 'a'))))
  check "reject: digest with z" (refused (decodeDigest (.str (repeated 63 'a' ++ "z"))))
  check "reject: digest as a number" (refused (decodeDigest (json "0")))
  check "reject: natural with a fraction" (refused (decodeNat (json "2.5")))
  check "reject: natural with a zero fraction" (refused (decodeNat (json "2.0")))
  check "reject: negative natural" (refused (decodeNat (json "-1")))
  check "reject: natural as a string" (refused (decodeNat (json "\"2\"")))
  check "reject: ticket at 2^53" (refused (decodeTicket (json "9007199254740992")))
  check "reject: unknown design" (refused (decodeDesign (.str "other")))
  check "reject: unknown arm" (refused (decodeArm (.str "left")))
  check "reject: unknown status" (refused (decodeStatus (.str "done")))
  check "reject: vetoed as a bare string" (refused (decodeDecision (.str "vetoed")))
  check "reject: unknown decision" (refused (decodeDecision (.str "stop")))
  check "reject: unknown scope" (refused (decodeExclusionScope (.str "outcome")))
  check "reject: unknown stake policy" (refused (decodeStakePolicy (json "{\"grid\":[0]}")))
  check "reject: missing study"
    (refused (EnrollRequest.fromJson? (json "{\"unit\":\"u1\",\"data\":{\"attributes\":[]}}")))
  check "reject: holds as a string"
    (refused (decodeVerdict (json s!"\{\"name\":\"c1\",\"holds\":\"true\",\"inputsDigest\":\"{repeated 64 '0'}\"}")))
  check "reject: attributes as an object" (refused (decodeEnrollmentData (json "{\"attributes\":{}}")))
  check "reject: attribute without a value"
    (refused (decodeEnrollmentData (json "{\"attributes\":[{\"name\":\"late\"}]}")))
  check "reject: selected as a number"
    (refused (decodeEnrollment (json "{\"ordinal\":0,\"unit\":\"u1\",\"ticket\":0,\"selected\":1,\"arm\":null,\"propensity\":null}")))
  check "reject: unknown call" (refused (Request.fromJson? (json "{\"delete\":{}}")))
  check "reject: unknown response" (refused (Response.fromJson? (json "{\"deleted\":{}}")))
  check "reject: request as an array" (refused (Request.fromJson? (json "[]")))
  check "reject: text that is not JSON" (refused (Request.ofText? "{"))
  check "reject: score response as an array" (refused (ScoreResponse.fromJson? (json "[]")))
  check "reject: specification with an unknown design"
    (refused (RegisterRequest.fromJson?
      (json ((RegisterRequest.toJson ⟨scoredSpec⟩).compress.replace "\"scored\"" "\"other\""))))

def admissionTests : Check Unit := do
  for r in requests do
    check s!"admit: request {r.call.name}" (admissible r.toText)
  for r in responses do
    check s!"admit: response {r.tag}" (admissible r.toText)
  check "admit: brackets inside a string" (admissible "\"[[[[[[[[[[[[[[[[[[[[[[[[\"")
  check "admit: escaped quote then brackets inside a string"
    (admissible "\"\\\"[[[[[[[[[[[[[[[[[[[[[[\"")
  check "admit: depth at the bound" (admissible (repeated 16 '[' ++ repeated 16 ']'))
  check "refuse: depth above the bound" (!admissible (repeated 17 '[' ++ repeated 17 ']'))
  check "refuse: 40 levels" (!admissible (repeated 40 '['))
  check "refuse: 100000 levels" (!admissible (repeated 100000 '['))
  check "refuse: exponent" (!admissible "{\"n\":1e999999999}")
  check "refuse: fraction" (!admissible "{\"n\":2.5}")
  check "refuse: negative exponent" (!admissible "[-1E3]")
  check "admit: exponent letters outside a number" (admissible "[true,false,null]")
  check "text: deep request refused" (refused (Request.ofText? (repeated 40 '[')))
  check "text: exponent request refused" (refused (Request.ofText? "{\"read\":{\"study\":1e999999999}}"))
  check "text: number split by a space is refused by the parser"
    (refused (Request.ofText? "{\"read\":{\"study\":1 e3}}"))

def acceptanceTests : Check Unit := do
  checkEq "accept: uppercase hexadecimal"
    (decodeDigest (.str (digest1.toHexString.map Char.toUpper))) (.ok digest1)
  checkEq "accept: unreduced pair" (decodeRat (json "{\"num\":\"6\",\"den\":\"14\"}")) (.ok (3 / 7))
  checkEq "accept: leading zeros" (decodeRat (json "{\"num\":\"007\",\"den\":\"1\"}")) (.ok 7)
  checkEq "accept: negative zero" (decodeRat (json "{\"num\":\"-0\",\"den\":\"1\"}")) (.ok 0)
  checkEq "accept: exponent normalized" (decodeNat (json "1e3")) (.ok 1000)
  checkEq "accept: duplicated key takes the last value"
    (decodeNat (((json "{\"a\":1,\"a\":2}").getObjVal? "a").toOption.getD .null)) (.ok 2)
  checkEq "accept: unread key"
    (AdmitRequest.fromJson? (json "{\"study\":\"s\",\"unit\":\"u\",\"extra\":1}"))
    (.ok ⟨⟨"s"⟩, ⟨"u"⟩⟩)
  checkEq "accept: score response with keys" (ScoreResponse.fromJson? (json "{\"x\":1}")) (.ok ⟨⟩)

/-! ### The dispatch through the in-memory runtime -/

/-- The ticket source of the tests: scripted values first, then a counter. -/
abbrev Tickets := StateM (List Nat × Nat)

instance : TicketSource Tickets where
  draw := do
    let (scripted, counter) ← get
    match scripted with
    | t :: rest =>
      set (rest, counter)
      pure ⟨t % 2 ^ 53, Nat.mod_lt _ (by decide)⟩
    | [] =>
      set (([] : List Nat), counter + 1)
      pure ⟨counter % 2 ^ 53, Nat.mod_lt _ (by decide)⟩

/-- The in-memory runtime over the test ticket source, with rational
outcomes. -/
abbrev Run := InMemory Rat Tickets

/-- Runs a program under the host from the empty store, the counter starting
at `1000`. -/
def runFresh {α : Type} (x : Run α) : Except Savi.Error (α × Store) :=
  (InMemory.run x host (Store.initial [])).run' ([], 1000)

/-- `Register` through the dispatch. -/
def registerBy (s : StudySpec) : Run (Option StudyId) := do
  match ← call (.register ⟨s⟩) with
  | .register r => pure (some r.study)
  | _ => pure none

/-- `Enroll`, `Score` and `Admit` of a unit without an arm through the
dispatch, with the study's value digest. -/
def admitBy (id : StudyId) (u : String) (value : Rat) : Run (Option (Option String)) := do
  match ← call (.enroll ⟨id, unit u, plain⟩) with
  | .enroll _ =>
    match ← call (.score ⟨id, unit u, none, value, digest0⟩) with
    | .score _ =>
      match ← call (.admit ⟨id, unit u⟩) with
      | .admit r => pure (some r.rule)
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- `Evaluate` through the dispatch. -/
def evaluateBy (id : StudyId) (verdicts : List Verdict) : Run (Option Evaluation) := do
  match ← call (.evaluate ⟨id, verdicts⟩) with
  | .evaluate r => pure (some r.evaluation)
  | _ => pure none

/-- `Resume` through the dispatch. -/
def resumeBy (id : StudyId) : Run (Option Evaluation) := do
  match ← call (.resume ⟨id⟩) with
  | .resume r => pure (some r.evaluation)
  | _ => pure none

/-- `Read` through the dispatch. -/
def readBy (id : StudyId) : Run (Option StudyView) := do
  match ← call (.read ⟨id⟩) with
  | .read r => pure (some r.view)
  | _ => pure none

/-- The scored program of the fixtures, every call made through the
dispatch. -/
def scoredByCalls : Run (Option ScoredOutcome) := do
  let some id ← registerBy scoredSpec | pure none
  let some r1 ← admitBy id "u1" 5 | pure none
  let some e1 ← evaluateBy id holds | pure none
  let some resumed1 ← resumeBy id | pure none
  let some r2 ← admitBy id "u2" 1 | pure none
  let some resumed2 ← resumeBy id | pure none
  let some e2 ← evaluateBy id holds | pure none
  let some r3 ← admitBy id "u3" (-1) | pure none
  let some e3 ← evaluateBy id fails | pure none
  let some resumed3 ← resumeBy id | pure none
  let some view ← readBy id | pure none
  pure (some ⟨id, [r1, r2, r3], e1, resumed1, resumed2, e2, e3, resumed3, view⟩)

/-- The two scorings of `u1`: with a foreign value digest, then the store,
then with the study's. -/
def scoreTwice : Run (Response × Store × Response) := do
  let some id ← registerBy scoredSpec | pure (.refused ⟨"", ""⟩, Store.initial [], .refused ⟨"", ""⟩)
  let _ ← call (.enroll ⟨id, unit "u1", plain⟩)
  let r1 ← call (.score ⟨id, unit "u1", none, 5, digest1⟩)
  let st ← get
  let r2 ← call (.score ⟨id, unit "u1", none, 5, digest0⟩)
  pure (r1, st, r2)

/-- Counts dispatches to registration without constructing stake components;
any other operation fails the test. -/
abbrev RegisterProbe := StateT Nat (Except String)

instance : Runtime RegisterProbe where
  register _ := do
    modify (· + 1)
    pure ⟨"registered"⟩
  enroll _ _ _ := throw "unexpected enrollment"
  score _ _ _ _ := throw "unexpected scoring"
  admit _ _ := throw "unexpected admission"
  evaluate _ _ := throw "unexpected evaluation"
  resume _ := throw "unexpected resume"
  read _ := throw "unexpected read"

/-- A grid is admitted to the runtime exactly when expected; a refusal
must answer before any registration call. The wire codec still round-trips
specifications on either side of the service admission bounds. -/
def checkGridDispatch (name : String) (exponents : List Nat) (accepted : Bool) : Check Unit := do
  let request : Request := .register ⟨{ scoredSpec with stakes := .constantGrid exponents }⟩
  checkEq s!"grid: {name}: codec round trip" (Request.ofText? request.toText) (.ok request)
  let expected : Response := if accepted then .register ⟨⟨"registered"⟩⟩
    else .refused Savi.Service.Error.stakeGridTooLarge
  checkEq s!"grid: {name}: response and runtime calls"
    ((call (m := RegisterProbe) request).run 0) (.ok (expected, if accepted then 1 else 0))

def gridAdmissionTests : Check Unit := do
  checkGridDispatch "exponent boundary" [1024] true
  checkGridDispatch "excessive exponent" [1025] false
  checkGridDispatch "large decimal exponent without component construction"
    [1000000000000000000000000000000] false
  checkGridDispatch "zero exponents at aggregate boundary" (List.replicate 4096 0) true
  checkGridDispatch "too many zero exponents" (List.replicate 4097 0) false
  checkGridDispatch "low exponents at aggregate boundary" (List.replicate 2048 1) true
  checkGridDispatch "too many low exponents" (List.replicate 2049 1) false
  checkGridDispatch "mixed aggregate boundary" [1024, 1024, 1024, 1020] true
  checkGridDispatch "mixed aggregate excess" [1024, 1024, 1024, 1021] false
  match runFresh (call (.register ⟨{ scoredSpec with stakes := .constantGrid [1024] }⟩)) with
  | .ok (.register _, st) =>
    checkEq "grid: exponent boundary reaches in-memory registration" st.studies.length 1
  | _ => check "grid: exponent boundary registration failed" false
  match runFresh (call (.register ⟨{ scoredSpec with stakes := .constantGrid [] }⟩)) with
  | .error (.invalidSpecification _) => pure ()
  | _ => check "grid: empty grid must still fail runtime validation" false

def dispatchTests : Check Unit := do
  match runFresh (call (.register ⟨predictableSpec⟩)) with
  | .ok (r, st) =>
    checkEq "dispatch: predictable policy refused" r (.refused Savi.Service.Error.predictablePolicy)
    checkEq "dispatch: nothing registered" st.studies.length 0
  | .error e => check s!"dispatch: predictable policy raised {repr e}" false
  match runFresh scoreTwice with
  | .ok ((r1, st1, r2), st2) =>
    checkEq "dispatch: foreign digest refused" r1
      (.refused (Savi.Service.Error.ofRuntime .scoreDigestMismatch))
    checkEq "dispatch: no score stored after the refusal" st1.scoreRows.length 0
    checkEq "dispatch: the study's digest scores" r2 (.score ⟨⟩)
    checkEq "dispatch: the clipped score is stored" (st2.scoreRows.map fun r => (r.2.value, r.2.clipped))
      [(2, true)]
  | .error e => check s!"dispatch: scoring raised {repr e}" false
  match runFresh scoredByCalls, runFresh (scored Run) with
  | .ok (some byCalls, _), .ok (direct, _) =>
    checkEq "dispatch: the scored study through requests" byCalls direct
    checkEq "dispatch: evidence of the rejection" byCalls.e2.evidence (39 / 16)
    checkEq "dispatch: status read" byCalls.view.study.status .terminal
  | .ok (none, _), _ => check "dispatch: a call of the scored study returned another response" false
  | .error e, _ => check s!"dispatch: the scored study raised {repr e}" false
  | _, .error e => check s!"dispatch: the runtime's scored study raised {repr e}" false
  match runFresh (call (.read ⟨⟨"missing"⟩⟩)) with
  | .ok _ => check "dispatch: reading a missing study answered" false
  | .error e => checkEq "dispatch: reading a missing study raises unknownStudy" e .unknownStudy

def tests : Check Unit := do
  roundTripTests
  textTests
  rejectionTests
  admissionTests
  acceptanceTests
  gridAdmissionTests
  dispatchTests

def main : IO UInt32 := do
  let ((), failures) ← tests.run #[]
  if failures.isEmpty then
    IO.println "service tests passed"
    return 0
  for failure in failures do
    IO.eprintln s!"FAIL {failure}"
  return 1
