import Savi.Store.Json
import Savi.Runtime.Store
import Savi.Runtime.Ops

/-!
# The request and response encoding

The seven calls of the service surface as transport-agnostic request and
response values with their JSON encoding: exact rationals as objects of
decimal numerator and denominator strings, digests as 64 hexadecimal digits,
identities as strings, natural numbers as JSON numbers, each closed set by
its constructor name, and a refusal as its stable code with a message. The
encoders produce a `Lean.Json` value and the decoders consume one; the
round trip of every value is proved at that level, and the text forms go
through `Lean.Json.compress` and `Lean.Json.parse`, the parse admitting a
text only within a bracket depth bound and without fractions or exponents
(`admissible`). The codecs of the
specification's parts are the store's, whose round trips are proved there.
-/

namespace Savi.Service

open Lean (Json)

/-! ### The wire error -/

/-- A refusal on the wire: a stable code and a message. -/
structure Error where
  /-- The stable code: the constructor name of the runtime's refusal, or one
  of the codes of the service. -/
  code : String
  /-- The message, for a reader. -/
  message : String
deriving DecidableEq, Repr

/-- The wire form of a runtime refusal: its constructor name as the code and
its meaning as the message, with the reason of `invalidSpecification` and
the rule of `unregisteredRule` appended. -/
def Error.ofRuntime : Savi.Error → Error
  | .invalidSpecification reason =>
    ⟨"invalidSpecification", s!"the specification fails validation: {reason}"⟩
  | .scoreDigestMismatch => ⟨"scoreDigestMismatch", "the value digest is not the study's"⟩
  | .stakeRuleMismatch =>
    ⟨"stakeRuleMismatch",
     "the study's predictable stake policy names no stake rule the host supplies, or the rule it names has no component"⟩
  | .duplicateStudy => ⟨"duplicateStudy", "a study with this identity is registered"⟩
  | .unknownStudy => ⟨"unknownStudy", "no study with this identity is registered"⟩
  | .unknownAccount => ⟨"unknownAccount", "the named error budget account does not exist"⟩
  | .budgetExceeded =>
    ⟨"budgetExceeded", "the charge would take the account's charges over its bound"⟩
  | .duplicateUnit => ⟨"duplicateUnit", "the unit is enrolled in the study"⟩
  | .notEnrolled => ⟨"notEnrolled", "the unit is not enrolled in the study"⟩
  | .notSelected => ⟨"notSelected", "the unit is not selected for scoring"⟩
  | .unregisteredRule rule =>
    ⟨"unregisteredRule",
     s!"the exclusion names a rule not registered with the scope it was applied in: {rule}"⟩
  | .armRequired => ⟨"armRequired", "the paired design needs the arm of the outcome"⟩
  | .armNotAllowed => ⟨"armNotAllowed", "only the paired design takes an arm with a score"⟩
  | .alreadyScored => ⟨"alreadyScored", "the unit has a score for this arm"⟩
  | .negativeEFactor => ⟨"negativeEFactor", "the direct design takes a nonnegative e-factor"⟩
  | .alreadyAdmitted => ⟨"alreadyAdmitted", "the unit is admitted"⟩
  | .scoresIncomplete => ⟨"scoresIncomplete", "the unit's scores are incomplete for the design"⟩
  | .verdictsMismatch =>
    ⟨"verdictsMismatch", "the verdicts do not name exactly the registered conditions"⟩
  | .alreadyEvaluated =>
    ⟨"alreadyEvaluated", "an evaluation of the current accepted prefix is stored"⟩
  | .duplicateEvaluation =>
    ⟨"duplicateEvaluation", "an evaluation with this identity is stored"⟩

/-- The refusal of a predictable stake policy at `Register`: the wire
encoding cannot carry a stake rule, which is a function of the accepted
prefix, so a predictable policy is bound in-process at registration. -/
def Error.predictablePolicy : Error :=
  ⟨"predictablePolicy",
   "the wire encoding cannot carry a stake rule; a predictable policy is bound in-process at registration"⟩

/-- The refusal of a constant stake grid exceeding the service's exponent
or aggregate cost bound before registration materializes its components. -/
def Error.stakeGridTooLarge : Error :=
  ⟨"stakeGridTooLarge",
   "the constant stake grid exceeds the service's exponent or aggregate cost limit"⟩

/-- The refusal of a request that is not JSON or does not decode as the
request of its call, with the decoder's message. -/
def Error.malformedRequest (message : String) : Error := ⟨"malformedRequest", message⟩

/-- The refusal of a path at which no call is served. -/
def Error.unknownRoute (path : String) : Error :=
  ⟨"unknownRoute", s!"no call is served at {path}"⟩

/-- The refusal of a route requested with a method other than `POST`. -/
def Error.methodNotAllowed (path : String) : Error :=
  ⟨"methodNotAllowed", s!"the call at {path} is made by POST"⟩

/-- A failure of the host's run that is not a refusal. -/
def Error.failure (message : String) : Error := ⟨"failure", message⟩

/-- An error as an object of its code and message. -/
def Error.toJson (e : Error) : Json :=
  Json.mkObj [("code", .str e.code), ("message", .str e.message)]

/-- An error from an object of its code and message. -/
def Error.fromJson? (j : Json) : Except String Error :=
  match j.getObjVal? "code", j.getObjVal? "message" with
  | .ok (.str code), .ok (.str message) => .ok ⟨code, message⟩
  | _, _ => .error "an error was expected with its code and message"

/-- The encoding of an error decodes to it. -/
theorem error_roundtrip (e : Error) : Error.fromJson? (Error.toJson e) = .ok e := by
  have hc : (Error.toJson e).getObjVal? "code" = .ok (.str e.code) :=
    Store.Json.getObjVal?_mkObj (by simp +decide) (by simp)
  have hm : (Error.toJson e).getObjVal? "message" = .ok (.str e.message) :=
    Store.Json.getObjVal?_mkObj (by simp +decide) (by simp)
  unfold Error.fromJson?
  rw [hc, hm]

/-! ### The values of the calls -/

namespace Json

open Savi.Store.Json

/-- Looking up a key of an object built from pairs with distinct keys and
decoding it yields what the key's value decodes to. -/
theorem getObjVal?_bind_mkObj {l : List (String × Json)} {α : Type} {k : String} {v : Json}
    {dec : Json → Except String α} {a : α} (hd : (l.map Prod.fst).Pairwise (· ≠ ·))
    (hm : (k, v) ∈ l) (hdec : dec v = .ok a) :
    ((Json.mkObj l).getObjVal? k >>= dec) = .ok a := by
  rw [getObjVal?_mkObj hd hm]
  exact hdec

/-- Looking up a key of a one-key object under another key fails. -/
theorem getObjVal?_mkObj_single_ne {k k' : String} {v : Json} (h : k' ≠ k) :
    (Json.mkObj [(k, v)]).getObjVal? k' = .error s!"property not found: {k'}" :=
  getObjVal?_mkObj_absent (by simp [h])

/-- Looking up the key of a one-key object finds its value. -/
theorem getObjVal?_mkObj_single (k : String) (v : Json) :
    (Json.mkObj [(k, v)]).getObjVal? k = .ok v :=
  getObjVal?_mkObj (by simp) (by simp)

/-- A Boolean as a JSON Boolean. -/
def encodeBool (b : Bool) : Json := .bool b

/-- A Boolean from a JSON Boolean. -/
def decodeBool : Json → Except String Bool
  | .bool b => .ok b
  | _ => .error "a boolean was expected"

/-- The encoding of a Boolean decodes to it. -/
theorem bool_roundtrip (b : Bool) : decodeBool (encodeBool b) = .ok b := rfl

/-- A string as a JSON string. -/
def encodeString (s : String) : Json := .str s

/-- A string from a JSON string. -/
def decodeString : Json → Except String String
  | .str s => .ok s
  | _ => .error "a string was expected"

/-- The encoding of a string decodes to it. -/
theorem string_roundtrip (s : String) : decodeString (encodeString s) = .ok s := rfl

/-- The encoding of a string is never `null`. -/
theorem encodeString_ne_null (s : String) : encodeString s ≠ .null := by simp [encodeString]

/-- The encoding of a rational is never `null`. -/
theorem encodeRat_ne_null (q : Rat) : encodeRat q ≠ .null := by simp [encodeRat, Json.mkObj]

/-- A ticket as the JSON number of its value. -/
def encodeTicket (t : Ticket) : Json := encodeNat t.value

/-- A ticket from a JSON number below `2^53`. -/
def decodeTicket (j : Json) : Except String Ticket :=
  match decodeNat j with
  | .ok n => if h : n < 2 ^ 53 then .ok ⟨n, h⟩ else .error "a ticket was expected below 2^53"
  | .error e => .error e

/-- The encoding of a ticket decodes to it. -/
theorem ticket_roundtrip (t : Ticket) : decodeTicket (encodeTicket t) = .ok t := by
  simp only [decodeTicket, encodeTicket, decodeNat_encodeNat]
  rw [dif_pos t.lt]

/-- An arm by its name. -/
def encodeArm : Arm → Json
  | .baseline => .str "baseline"
  | .candidate => .str "candidate"

/-- An arm from its name. -/
def decodeArm : Json → Except String Arm
  | .str "baseline" => .ok .baseline
  | .str "candidate" => .ok .candidate
  | _ => .error "an arm name was expected"

/-- The encoding of an arm decodes to it. -/
theorem arm_roundtrip (a : Arm) : decodeArm (encodeArm a) = .ok a := by
  cases a <;> rfl

/-- The encoding of an arm is never `null`. -/
theorem encodeArm_ne_null (a : Arm) : encodeArm a ≠ .null := by
  cases a <;> simp [encodeArm]

/-- A study identity as its text. -/
def encodeStudyId (id : StudyId) : Json := .str id.value

/-- A study identity from its text. -/
def decodeStudyId : Json → Except String StudyId
  | .str s => .ok ⟨s⟩
  | _ => .error "a study identity was expected as text"

/-- The encoding of a study identity decodes to it. -/
theorem studyId_roundtrip (id : StudyId) : decodeStudyId (encodeStudyId id) = .ok id := rfl

/-- A unit identity as its text. -/
def encodeUnitId (u : UnitId) : Json := .str u.value

/-- A unit identity from its text. -/
def decodeUnitId : Json → Except String UnitId
  | .str s => .ok ⟨s⟩
  | _ => .error "a unit identity was expected as text"

/-- The encoding of a unit identity decodes to it. -/
theorem unitId_roundtrip (u : UnitId) : decodeUnitId (encodeUnitId u) = .ok u := rfl

/-- An evaluation identity as its text. -/
def encodeEvaluationId (e : EvaluationId) : Json := .str e.value

/-- An evaluation identity from its text. -/
def decodeEvaluationId : Json → Except String EvaluationId
  | .str s => .ok ⟨s⟩
  | _ => .error "an evaluation identity was expected as text"

/-- The encoding of an evaluation identity decodes to it. -/
theorem evaluationId_roundtrip (e : EvaluationId) :
    decodeEvaluationId (encodeEvaluationId e) = .ok e := rfl

/-- The encoding of an evaluation identity is never `null`. -/
theorem encodeEvaluationId_ne_null (e : EvaluationId) : encodeEvaluationId e ≠ .null := by
  simp [encodeEvaluationId]

/-- A status by its name. -/
def encodeStatus : Status → Json
  | .active => .str "active"
  | .terminal => .str "terminal"

/-- A status from its name. -/
def decodeStatus : Json → Except String Status
  | .str "active" => .ok .active
  | .str "terminal" => .ok .terminal
  | _ => .error "a status name was expected"

/-- The encoding of a status decodes to it. -/
theorem status_roundtrip (s : Status) : decodeStatus (encodeStatus s) = .ok s := by
  cases s <;> rfl

/-- An attribute of enrollment data: its name and its value. -/
def encodeAttribute (a : String × String) : Json :=
  Json.mkObj [("name", encodeString a.1), ("value", encodeString a.2)]

/-- An attribute from its encoding. -/
def decodeAttribute (j : Json) : Except String (String × String) := do
  let name ← j.getObjVal? "name" >>= decodeString
  let value ← j.getObjVal? "value" >>= decodeString
  pure (name, value)

/-- The encoding of an attribute decodes to it. -/
theorem attribute_roundtrip (a : String × String) :
    decodeAttribute (encodeAttribute a) = .ok a := by
  have hn : ((encodeAttribute a).getObjVal? "name" >>= decodeString) = .ok a.1 :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (string_roundtrip a.1)
  have hv : ((encodeAttribute a).getObjVal? "value" >>= decodeString) = .ok a.2 :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (string_roundtrip a.2)
  unfold decodeAttribute
  rw [hn, hv]
  rfl

/-- Enrollment data: its attributes. -/
def encodeEnrollmentData (d : EnrollmentData) : Json :=
  Json.mkObj [("attributes", encodeList encodeAttribute d.attributes)]

/-- Enrollment data from its encoding. -/
def decodeEnrollmentData (j : Json) : Except String EnrollmentData := do
  let attributes ← j.getObjVal? "attributes" >>= decodeList decodeAttribute
  pure ⟨attributes⟩

/-- The encoding of enrollment data decodes to it. -/
theorem enrollmentData_roundtrip (d : EnrollmentData) :
    decodeEnrollmentData (encodeEnrollmentData d) = .ok d := by
  have ha : ((encodeEnrollmentData d).getObjVal? "attributes" >>= decodeList decodeAttribute) =
      .ok d.attributes :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeList_encodeList attribute_roundtrip d.attributes)
  unfold decodeEnrollmentData
  rw [ha]
  rfl

/-- An enrollment: its ordinal, unit, ticket, selection, arm and
propensity. -/
def encodeEnrollment (e : Enrollment) : Json :=
  Json.mkObj [("ordinal", encodeNat e.ordinal),
    ("unit", encodeUnitId e.unit),
    ("ticket", encodeTicket e.ticket),
    ("selected", encodeBool e.selected),
    ("arm", encodeOption encodeArm e.arm),
    ("propensity", encodeOption encodeRat e.propensity)]

/-- An enrollment from its encoding. -/
def decodeEnrollment (j : Json) : Except String Enrollment := do
  let ordinal ← j.getObjVal? "ordinal" >>= decodeNat
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  let ticket ← j.getObjVal? "ticket" >>= decodeTicket
  let selected ← j.getObjVal? "selected" >>= decodeBool
  let arm ← j.getObjVal? "arm" >>= decodeOption decodeArm
  let propensity ← j.getObjVal? "propensity" >>= decodeOption decodeRat
  pure ⟨ordinal, unit, ticket, selected, arm, propensity⟩

/-- The encoding of an enrollment decodes to it. -/
theorem enrollment_roundtrip (e : Enrollment) : decodeEnrollment (encodeEnrollment e) = .ok e := by
  have h1 : ((encodeEnrollment e).getObjVal? "ordinal" >>= decodeNat) = .ok e.ordinal :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeNat_encodeNat e.ordinal)
  have h2 : ((encodeEnrollment e).getObjVal? "unit" >>= decodeUnitId) = .ok e.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip e.unit)
  have h3 : ((encodeEnrollment e).getObjVal? "ticket" >>= decodeTicket) = .ok e.ticket :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (ticket_roundtrip e.ticket)
  have h4 : ((encodeEnrollment e).getObjVal? "selected" >>= decodeBool) = .ok e.selected :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (bool_roundtrip e.selected)
  have h5 : ((encodeEnrollment e).getObjVal? "arm" >>= decodeOption decodeArm) = .ok e.arm :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeOption_encodeOption arm_roundtrip encodeArm_ne_null e.arm)
  have h6 : ((encodeEnrollment e).getObjVal? "propensity" >>= decodeOption decodeRat) =
      .ok e.propensity :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeOption_encodeOption decodeRat_encodeRat encodeRat_ne_null e.propensity)
  unfold decodeEnrollment
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-- A verdict: its condition's name, whether the condition holds, and the
digest of the inputs. -/
def encodeVerdict (v : Verdict) : Json :=
  Json.mkObj [("name", encodeString v.name),
    ("holds", encodeBool v.holds),
    ("inputsDigest", encodeDigest v.inputsDigest)]

/-- A verdict from its encoding. -/
def decodeVerdict (j : Json) : Except String Verdict := do
  let name ← j.getObjVal? "name" >>= decodeString
  let holds ← j.getObjVal? "holds" >>= decodeBool
  let inputsDigest ← j.getObjVal? "inputsDigest" >>= decodeDigest
  pure ⟨name, holds, inputsDigest⟩

/-- The encoding of a verdict decodes to it. -/
theorem verdict_roundtrip (v : Verdict) : decodeVerdict (encodeVerdict v) = .ok v := by
  have h1 : ((encodeVerdict v).getObjVal? "name" >>= decodeString) = .ok v.name :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (string_roundtrip v.name)
  have h2 : ((encodeVerdict v).getObjVal? "holds" >>= decodeBool) = .ok v.holds :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (bool_roundtrip v.holds)
  have h3 : ((encodeVerdict v).getObjVal? "inputsDigest" >>= decodeDigest) = .ok v.inputsDigest :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeDigest_encodeDigest v.inputsDigest)
  unfold decodeVerdict
  rw [h1, h2, h3]
  rfl

/-- A decision by its name, or `vetoed` with the names of the failing
conditions. -/
def encodeDecision : Decision → Json
  | .continue => .str "continue"
  | .rejectNull => .str "rejectNull"
  | .exhausted => .str "exhausted"
  | .vetoed failing => Json.mkObj [("vetoed", encodeList encodeString failing)]

/-- A decision from its encoding. -/
def decodeDecision : Json → Except String Decision
  | .str "continue" => .ok .continue
  | .str "rejectNull" => .ok .rejectNull
  | .str "exhausted" => .ok .exhausted
  | j =>
    match j.getObjVal? "vetoed" with
    | .ok failing => (decodeList decodeString failing).map .vetoed
    | .error _ => .error "a decision was expected"

/-- The encoding of a decision decodes to it. -/
theorem decision_roundtrip (d : Decision) : decodeDecision (encodeDecision d) = .ok d := by
  cases d with
  | vetoed failing =>
    have hv : (encodeDecision (.vetoed failing)).getObjVal? "vetoed" =
        .ok (encodeList encodeString failing) :=
      getObjVal?_mkObj (by simp +decide) (by simp)
    simp only [encodeDecision, Json.mkObj] at hv ⊢
    simp only [decodeDecision, hv, decodeList_encodeList string_roundtrip, Except.map]
  | _ => rfl

/-- An evaluation: its identity, the length and digest of the accepted
prefix, the component wealths, the evidence, the verdicts, the decision and
the identity of the library build. -/
def encodeEvaluation (e : Evaluation) : Json :=
  Json.mkObj [("id", encodeEvaluationId e.id),
    ("prefixLength", encodeNat e.prefixLength),
    ("prefixDigest", encodeDigest e.prefixDigest),
    ("components", encodeList encodeRat e.components),
    ("evidence", encodeRat e.evidence),
    ("verdicts", encodeList encodeVerdict e.verdicts),
    ("decision", encodeDecision e.decision),
    ("runtimeDigest", encodeDigest e.runtimeDigest)]

/-- An evaluation from its encoding. -/
def decodeEvaluation (j : Json) : Except String Evaluation := do
  let id ← j.getObjVal? "id" >>= decodeEvaluationId
  let prefixLength ← j.getObjVal? "prefixLength" >>= decodeNat
  let prefixDigest ← j.getObjVal? "prefixDigest" >>= decodeDigest
  let components ← j.getObjVal? "components" >>= decodeList decodeRat
  let evidence ← j.getObjVal? "evidence" >>= decodeRat
  let verdicts ← j.getObjVal? "verdicts" >>= decodeList decodeVerdict
  let decision ← j.getObjVal? "decision" >>= decodeDecision
  let runtimeDigest ← j.getObjVal? "runtimeDigest" >>= decodeDigest
  pure ⟨id, prefixLength, prefixDigest, components, evidence, verdicts, decision, runtimeDigest⟩

/-- The encoding of an evaluation decodes to it. -/
theorem evaluation_roundtrip (e : Evaluation) : decodeEvaluation (encodeEvaluation e) = .ok e := by
  have h1 : ((encodeEvaluation e).getObjVal? "id" >>= decodeEvaluationId) = .ok e.id :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (evaluationId_roundtrip e.id)
  have h2 : ((encodeEvaluation e).getObjVal? "prefixLength" >>= decodeNat) = .ok e.prefixLength :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeNat_encodeNat e.prefixLength)
  have h3 : ((encodeEvaluation e).getObjVal? "prefixDigest" >>= decodeDigest) = .ok e.prefixDigest :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeDigest_encodeDigest e.prefixDigest)
  have h4 : ((encodeEvaluation e).getObjVal? "components" >>= decodeList decodeRat) =
      .ok e.components :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeList_encodeList decodeRat_encodeRat e.components)
  have h5 : ((encodeEvaluation e).getObjVal? "evidence" >>= decodeRat) = .ok e.evidence :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeRat_encodeRat e.evidence)
  have h6 : ((encodeEvaluation e).getObjVal? "verdicts" >>= decodeList decodeVerdict) =
      .ok e.verdicts :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeList_encodeList verdict_roundtrip e.verdicts)
  have h7 : ((encodeEvaluation e).getObjVal? "decision" >>= decodeDecision) = .ok e.decision :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decision_roundtrip e.decision)
  have h8 : ((encodeEvaluation e).getObjVal? "runtimeDigest" >>= decodeDigest) =
      .ok e.runtimeDigest :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeDigest_encodeDigest e.runtimeDigest)
  unfold decodeEvaluation
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

/-- A study row: its identity, specification, the digests of the
specification and of the value function, its status and its terminal
evaluation. -/
def encodeStudy (s : Study) : Json :=
  Json.mkObj [("id", encodeStudyId s.id),
    ("specification", encodeStudySpec s.specification),
    ("specificationDigest", encodeDigest s.specificationDigest),
    ("scoreDigest", encodeDigest s.scoreDigest),
    ("status", encodeStatus s.status),
    ("terminalEvaluation", encodeOption encodeEvaluationId s.terminalEvaluation)]

/-- A study row from its encoding. -/
def decodeStudy (j : Json) : Except String Study := do
  let id ← j.getObjVal? "id" >>= decodeStudyId
  let specification ← j.getObjVal? "specification" >>= decodeStudySpec
  let specificationDigest ← j.getObjVal? "specificationDigest" >>= decodeDigest
  let scoreDigest ← j.getObjVal? "scoreDigest" >>= decodeDigest
  let status ← j.getObjVal? "status" >>= decodeStatus
  let terminalEvaluation ← j.getObjVal? "terminalEvaluation" >>= decodeOption decodeEvaluationId
  pure ⟨id, specification, specificationDigest, scoreDigest, status, terminalEvaluation⟩

/-- The encoding of a study row decodes to it. -/
theorem study_roundtrip (s : Study) : decodeStudy (encodeStudy s) = .ok s := by
  have h1 : ((encodeStudy s).getObjVal? "id" >>= decodeStudyId) = .ok s.id :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip s.id)
  have h2 : ((encodeStudy s).getObjVal? "specification" >>= decodeStudySpec) = .ok s.specification :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeStudySpec_encodeStudySpec s.specification)
  have h3 : ((encodeStudy s).getObjVal? "specificationDigest" >>= decodeDigest) =
      .ok s.specificationDigest :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeDigest_encodeDigest s.specificationDigest)
  have h4 : ((encodeStudy s).getObjVal? "scoreDigest" >>= decodeDigest) = .ok s.scoreDigest :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeDigest_encodeDigest s.scoreDigest)
  have h5 : ((encodeStudy s).getObjVal? "status" >>= decodeStatus) = .ok s.status :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (status_roundtrip s.status)
  have h6 : ((encodeStudy s).getObjVal? "terminalEvaluation" >>= decodeOption decodeEvaluationId) =
      .ok s.terminalEvaluation :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeOption_encodeOption evaluationId_roundtrip encodeEvaluationId_ne_null
        s.terminalEvaluation)
  unfold decodeStudy
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-- A score row: its unit, arm, value and whether the value was clipped. -/
def encodeScore (r : Score) : Json :=
  Json.mkObj [("unit", encodeUnitId r.unit),
    ("arm", encodeOption encodeArm r.arm),
    ("value", encodeRat r.value),
    ("clipped", encodeBool r.clipped)]

/-- A score row from its encoding. -/
def decodeScore (j : Json) : Except String Score := do
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  let arm ← j.getObjVal? "arm" >>= decodeOption decodeArm
  let value ← j.getObjVal? "value" >>= decodeRat
  let clipped ← j.getObjVal? "clipped" >>= decodeBool
  pure ⟨unit, arm, value, clipped⟩

/-- The encoding of a score row decodes to it. -/
theorem score_roundtrip (r : Score) : decodeScore (encodeScore r) = .ok r := by
  have h1 : ((encodeScore r).getObjVal? "unit" >>= decodeUnitId) = .ok r.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip r.unit)
  have h2 : ((encodeScore r).getObjVal? "arm" >>= decodeOption decodeArm) = .ok r.arm :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeOption_encodeOption arm_roundtrip encodeArm_ne_null r.arm)
  have h3 : ((encodeScore r).getObjVal? "value" >>= decodeRat) = .ok r.value :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeRat_encodeRat r.value)
  have h4 : ((encodeScore r).getObjVal? "clipped" >>= decodeBool) = .ok r.clipped :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (bool_roundtrip r.clipped)
  unfold decodeScore
  rw [h1, h2, h3, h4]
  rfl

/-- An admission: its position and unit. -/
def encodeAdmission (a : Admission) : Json :=
  Json.mkObj [("position", encodeNat a.position), ("unit", encodeUnitId a.unit)]

/-- An admission from its encoding. -/
def decodeAdmission (j : Json) : Except String Admission := do
  let position ← j.getObjVal? "position" >>= decodeNat
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  pure ⟨position, unit⟩

/-- The encoding of an admission decodes to it. -/
theorem admission_roundtrip (a : Admission) : decodeAdmission (encodeAdmission a) = .ok a := by
  have h1 : ((encodeAdmission a).getObjVal? "position" >>= decodeNat) = .ok a.position :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeNat_encodeNat a.position)
  have h2 : ((encodeAdmission a).getObjVal? "unit" >>= decodeUnitId) = .ok a.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip a.unit)
  unfold decodeAdmission
  rw [h1, h2]
  rfl

/-- An exclusion: its unit and the rule that excluded it. -/
def encodeExclusion (x : Exclusion) : Json :=
  Json.mkObj [("unit", encodeUnitId x.unit), ("rule", encodeString x.rule)]

/-- An exclusion from its encoding. -/
def decodeExclusion (j : Json) : Except String Exclusion := do
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  let rule ← j.getObjVal? "rule" >>= decodeString
  pure ⟨unit, rule⟩

/-- The encoding of an exclusion decodes to it. -/
theorem exclusion_roundtrip (x : Exclusion) : decodeExclusion (encodeExclusion x) = .ok x := by
  have h1 : ((encodeExclusion x).getObjVal? "unit" >>= decodeUnitId) = .ok x.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip x.unit)
  have h2 : ((encodeExclusion x).getObjVal? "rule" >>= decodeString) = .ok x.rule :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (string_roundtrip x.rule)
  unfold decodeExclusion
  rw [h1, h2]
  rfl

/-- A study with its relations: the study row, its enrollments, scores,
admissions, exclusions and evaluations, the components and verdicts of each
evaluation nested in it. -/
def encodeStudyView (v : StudyView) : Json :=
  Json.mkObj [("study", encodeStudy v.study),
    ("enrollments", encodeList encodeEnrollment v.enrollments),
    ("scores", encodeList encodeScore v.scores),
    ("admissions", encodeList encodeAdmission v.admissions),
    ("exclusions", encodeList encodeExclusion v.exclusions),
    ("evaluations", encodeList encodeEvaluation v.evaluations)]

/-- A study with its relations from its encoding. -/
def decodeStudyView (j : Json) : Except String StudyView := do
  let study ← j.getObjVal? "study" >>= decodeStudy
  let enrollments ← j.getObjVal? "enrollments" >>= decodeList decodeEnrollment
  let scores ← j.getObjVal? "scores" >>= decodeList decodeScore
  let admissions ← j.getObjVal? "admissions" >>= decodeList decodeAdmission
  let exclusions ← j.getObjVal? "exclusions" >>= decodeList decodeExclusion
  let evaluations ← j.getObjVal? "evaluations" >>= decodeList decodeEvaluation
  pure ⟨study, enrollments, scores, admissions, exclusions, evaluations⟩

/-- The encoding of a study with its relations decodes to it. -/
theorem studyView_roundtrip (v : StudyView) : decodeStudyView (encodeStudyView v) = .ok v := by
  have h1 : ((encodeStudyView v).getObjVal? "study" >>= decodeStudy) = .ok v.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (study_roundtrip v.study)
  have h2 : ((encodeStudyView v).getObjVal? "enrollments" >>= decodeList decodeEnrollment) =
      .ok v.enrollments :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeList_encodeList enrollment_roundtrip v.enrollments)
  have h3 : ((encodeStudyView v).getObjVal? "scores" >>= decodeList decodeScore) = .ok v.scores :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeList_encodeList score_roundtrip v.scores)
  have h4 : ((encodeStudyView v).getObjVal? "admissions" >>= decodeList decodeAdmission) =
      .ok v.admissions :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeList_encodeList admission_roundtrip v.admissions)
  have h5 : ((encodeStudyView v).getObjVal? "exclusions" >>= decodeList decodeExclusion) =
      .ok v.exclusions :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeList_encodeList exclusion_roundtrip v.exclusions)
  have h6 : ((encodeStudyView v).getObjVal? "evaluations" >>= decodeList decodeEvaluation) =
      .ok v.evaluations :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeList_encodeList evaluation_roundtrip v.evaluations)
  unfold decodeStudyView
  rw [h1, h2, h3, h4, h5, h6]
  rfl

end Json

/-! ### The seven calls -/

/-- The seven calls of the service. -/
inductive Call
  /-- `Register(spec)`. -/
  | register
  /-- `Enroll(study, unit, data)`. -/
  | enroll
  /-- `Score(study, unit, arm, value)`. -/
  | score
  /-- `Admit(study, unit)`. -/
  | admit
  /-- `Evaluate(study, verdicts)`. -/
  | evaluate
  /-- `Resume(study)`. -/
  | resume
  /-- `Read(study)`. -/
  | read
deriving DecidableEq, Repr

/-- The name of a call: the tag of its request and response and the path of
its route. -/
def Call.name : Call → String
  | .register => "register"
  | .enroll => "enroll"
  | .score => "score"
  | .admit => "admit"
  | .evaluate => "evaluate"
  | .resume => "resume"
  | .read => "read"

/-- The call of a name. -/
def Call.ofName? : String → Option Call
  | "register" => some .register
  | "enroll" => some .enroll
  | "score" => some .score
  | "admit" => some .admit
  | "evaluate" => some .evaluate
  | "resume" => some .resume
  | "read" => some .read
  | _ => none

/-- The seven calls, in the order of the specification. -/
def Call.all : List Call := [.register, .enroll, .score, .admit, .evaluate, .resume, .read]

/-- The name of a call names that call. -/
theorem call_name_roundtrip (c : Call) : Call.ofName? c.name = some c := by
  cases c <;> rfl

open Savi.Store.Json Savi.Service.Json

/-! ### Requests -/

/-- `Register(spec)`. -/
structure RegisterRequest where
  /-- The specification to register. -/
  specification : StudySpec
deriving DecidableEq, Repr

/-- `Enroll(study, unit, data)`. -/
structure EnrollRequest where
  /-- The study. -/
  study : StudyId
  /-- The unit. -/
  unit : UnitId
  /-- The data known at enrollment. -/
  data : EnrollmentData
deriving DecidableEq, Repr

/-- `Score(study, unit, arm, value)` with the digest of the value function
that produced the value. -/
structure ScoreRequest where
  /-- The study. -/
  study : StudyId
  /-- The unit. -/
  unit : UnitId
  /-- The arm the outcome belongs to; `none` except under `paired`. -/
  arm : Option Arm
  /-- The score, or the e-factor under `direct`. -/
  value : Rat
  /-- The identity of the value function that produced the value. -/
  valueDigest : Digest
deriving DecidableEq, Repr

/-- `Admit(study, unit)`. -/
structure AdmitRequest where
  /-- The study. -/
  study : StudyId
  /-- The unit. -/
  unit : UnitId
deriving DecidableEq, Repr

/-- `Evaluate(study, verdicts)`. -/
structure EvaluateRequest where
  /-- The study. -/
  study : StudyId
  /-- The verdicts on the registered conditions. -/
  verdicts : List Verdict
deriving DecidableEq, Repr

/-- `Resume(study)`. -/
structure ResumeRequest where
  /-- The study. -/
  study : StudyId
deriving DecidableEq, Repr

/-- `Read(study)`. -/
structure ReadRequest where
  /-- The study. -/
  study : StudyId
deriving DecidableEq, Repr

/-- A register request as an object of its specification. -/
def RegisterRequest.toJson (r : RegisterRequest) : Json :=
  Json.mkObj [("specification", encodeStudySpec r.specification)]

/-- A register request from its encoding. -/
def RegisterRequest.fromJson? (j : Json) : Except String RegisterRequest := do
  let specification ← j.getObjVal? "specification" >>= decodeStudySpec
  pure ⟨specification⟩

/-- The encoding of a register request decodes to it. -/
theorem registerRequest_roundtrip (r : RegisterRequest) :
    RegisterRequest.fromJson? (RegisterRequest.toJson r) = .ok r := by
  have h1 : ((RegisterRequest.toJson r).getObjVal? "specification" >>= decodeStudySpec) =
      .ok r.specification :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeStudySpec_encodeStudySpec r.specification)
  unfold RegisterRequest.fromJson?
  rw [h1]
  rfl

/-- An enroll request as an object of its study, unit and data. -/
def EnrollRequest.toJson (r : EnrollRequest) : Json :=
  Json.mkObj [("study", encodeStudyId r.study),
    ("unit", encodeUnitId r.unit),
    ("data", encodeEnrollmentData r.data)]

/-- An enroll request from its encoding. -/
def EnrollRequest.fromJson? (j : Json) : Except String EnrollRequest := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  let data ← j.getObjVal? "data" >>= decodeEnrollmentData
  pure ⟨study, unit, data⟩

/-- The encoding of an enroll request decodes to it. -/
theorem enrollRequest_roundtrip (r : EnrollRequest) :
    EnrollRequest.fromJson? (EnrollRequest.toJson r) = .ok r := by
  have h1 : ((EnrollRequest.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  have h2 : ((EnrollRequest.toJson r).getObjVal? "unit" >>= decodeUnitId) = .ok r.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip r.unit)
  have h3 : ((EnrollRequest.toJson r).getObjVal? "data" >>= decodeEnrollmentData) = .ok r.data :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (enrollmentData_roundtrip r.data)
  unfold EnrollRequest.fromJson?
  rw [h1, h2, h3]
  rfl

/-- A score request as an object of its study, unit, arm, value and value
digest. -/
def ScoreRequest.toJson (r : ScoreRequest) : Json :=
  Json.mkObj [("study", encodeStudyId r.study),
    ("unit", encodeUnitId r.unit),
    ("arm", encodeOption encodeArm r.arm),
    ("value", encodeRat r.value),
    ("valueDigest", encodeDigest r.valueDigest)]

/-- A score request from its encoding. -/
def ScoreRequest.fromJson? (j : Json) : Except String ScoreRequest := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  let arm ← j.getObjVal? "arm" >>= decodeOption decodeArm
  let value ← j.getObjVal? "value" >>= decodeRat
  let valueDigest ← j.getObjVal? "valueDigest" >>= decodeDigest
  pure ⟨study, unit, arm, value, valueDigest⟩

/-- The encoding of a score request decodes to it. -/
theorem scoreRequest_roundtrip (r : ScoreRequest) :
    ScoreRequest.fromJson? (ScoreRequest.toJson r) = .ok r := by
  have h1 : ((ScoreRequest.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  have h2 : ((ScoreRequest.toJson r).getObjVal? "unit" >>= decodeUnitId) = .ok r.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip r.unit)
  have h3 : ((ScoreRequest.toJson r).getObjVal? "arm" >>= decodeOption decodeArm) = .ok r.arm :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeOption_encodeOption arm_roundtrip encodeArm_ne_null r.arm)
  have h4 : ((ScoreRequest.toJson r).getObjVal? "value" >>= decodeRat) = .ok r.value :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeRat_encodeRat r.value)
  have h5 : ((ScoreRequest.toJson r).getObjVal? "valueDigest" >>= decodeDigest) = .ok r.valueDigest :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeDigest_encodeDigest r.valueDigest)
  unfold ScoreRequest.fromJson?
  rw [h1, h2, h3, h4, h5]
  rfl

/-- An admit request as an object of its study and unit. -/
def AdmitRequest.toJson (r : AdmitRequest) : Json :=
  Json.mkObj [("study", encodeStudyId r.study), ("unit", encodeUnitId r.unit)]

/-- An admit request from its encoding. -/
def AdmitRequest.fromJson? (j : Json) : Except String AdmitRequest := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  let unit ← j.getObjVal? "unit" >>= decodeUnitId
  pure ⟨study, unit⟩

/-- The encoding of an admit request decodes to it. -/
theorem admitRequest_roundtrip (r : AdmitRequest) :
    AdmitRequest.fromJson? (AdmitRequest.toJson r) = .ok r := by
  have h1 : ((AdmitRequest.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  have h2 : ((AdmitRequest.toJson r).getObjVal? "unit" >>= decodeUnitId) = .ok r.unit :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (unitId_roundtrip r.unit)
  unfold AdmitRequest.fromJson?
  rw [h1, h2]
  rfl

/-- An evaluate request as an object of its study and verdicts. -/
def EvaluateRequest.toJson (r : EvaluateRequest) : Json :=
  Json.mkObj [("study", encodeStudyId r.study), ("verdicts", encodeList encodeVerdict r.verdicts)]

/-- An evaluate request from its encoding. -/
def EvaluateRequest.fromJson? (j : Json) : Except String EvaluateRequest := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  let verdicts ← j.getObjVal? "verdicts" >>= decodeList decodeVerdict
  pure ⟨study, verdicts⟩

/-- The encoding of an evaluate request decodes to it. -/
theorem evaluateRequest_roundtrip (r : EvaluateRequest) :
    EvaluateRequest.fromJson? (EvaluateRequest.toJson r) = .ok r := by
  have h1 : ((EvaluateRequest.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  have h2 : ((EvaluateRequest.toJson r).getObjVal? "verdicts" >>= decodeList decodeVerdict) =
      .ok r.verdicts :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (decodeList_encodeList verdict_roundtrip r.verdicts)
  unfold EvaluateRequest.fromJson?
  rw [h1, h2]
  rfl

/-- A resume request as an object of its study. -/
def ResumeRequest.toJson (r : ResumeRequest) : Json :=
  Json.mkObj [("study", encodeStudyId r.study)]

/-- A resume request from its encoding. -/
def ResumeRequest.fromJson? (j : Json) : Except String ResumeRequest := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  pure ⟨study⟩

/-- The encoding of a resume request decodes to it. -/
theorem resumeRequest_roundtrip (r : ResumeRequest) :
    ResumeRequest.fromJson? (ResumeRequest.toJson r) = .ok r := by
  have h1 : ((ResumeRequest.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  unfold ResumeRequest.fromJson?
  rw [h1]
  rfl

/-- A read request as an object of its study. -/
def ReadRequest.toJson (r : ReadRequest) : Json :=
  Json.mkObj [("study", encodeStudyId r.study)]

/-- A read request from its encoding. -/
def ReadRequest.fromJson? (j : Json) : Except String ReadRequest := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  pure ⟨study⟩

/-- The encoding of a read request decodes to it. -/
theorem readRequest_roundtrip (r : ReadRequest) :
    ReadRequest.fromJson? (ReadRequest.toJson r) = .ok r := by
  have h1 : ((ReadRequest.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  unfold ReadRequest.fromJson?
  rw [h1]
  rfl

/-! ### Responses -/

/-- What `Register` returns: the study identity. -/
structure RegisterResponse where
  /-- The identity of the registered study. -/
  study : StudyId
deriving DecidableEq, Repr

/-- What `Enroll` returns: the enrollment. -/
structure EnrollResponse where
  /-- The enrollment. -/
  enrollment : Enrollment
deriving DecidableEq, Repr

/-- What `Score` returns: nothing. -/
structure ScoreResponse where
deriving DecidableEq, Repr

/-- What `Admit` returns: `none` when the unit is admitted, else the rule
that excludes it. -/
structure AdmitResponse where
  /-- The rule that excluded the unit, if one did. -/
  rule : Option String
deriving DecidableEq, Repr

/-- What `Evaluate` returns: the evaluation. -/
structure EvaluateResponse where
  /-- The evaluation. -/
  evaluation : Evaluation
deriving DecidableEq, Repr

/-- What `Resume` returns: the evaluation. -/
structure ResumeResponse where
  /-- The evaluation. -/
  evaluation : Evaluation
deriving DecidableEq, Repr

/-- What `Read` returns: the study with its relations. -/
structure ReadResponse where
  /-- The study with its relations. -/
  view : StudyView
deriving DecidableEq, Repr

/-- A register response as an object of its study. -/
def RegisterResponse.toJson (r : RegisterResponse) : Json :=
  Json.mkObj [("study", encodeStudyId r.study)]

/-- A register response from its encoding. -/
def RegisterResponse.fromJson? (j : Json) : Except String RegisterResponse := do
  let study ← j.getObjVal? "study" >>= decodeStudyId
  pure ⟨study⟩

/-- The encoding of a register response decodes to it. -/
theorem registerResponse_roundtrip (r : RegisterResponse) :
    RegisterResponse.fromJson? (RegisterResponse.toJson r) = .ok r := by
  have h1 : ((RegisterResponse.toJson r).getObjVal? "study" >>= decodeStudyId) = .ok r.study :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp) (studyId_roundtrip r.study)
  unfold RegisterResponse.fromJson?
  rw [h1]
  rfl

/-- An enroll response as the object of its enrollment. -/
def EnrollResponse.toJson (r : EnrollResponse) : Json := encodeEnrollment r.enrollment

/-- An enroll response from the object of an enrollment. -/
def EnrollResponse.fromJson? (j : Json) : Except String EnrollResponse :=
  (decodeEnrollment j).map EnrollResponse.mk

/-- The encoding of an enroll response decodes to it. -/
theorem enrollResponse_roundtrip (r : EnrollResponse) :
    EnrollResponse.fromJson? (EnrollResponse.toJson r) = .ok r := by
  simp only [EnrollResponse.fromJson?, EnrollResponse.toJson, enrollment_roundtrip, Except.map]

/-- A score response as the empty object. -/
def ScoreResponse.toJson (_ : ScoreResponse) : Json := Json.mkObj []

/-- A score response from any object. -/
def ScoreResponse.fromJson? : Json → Except String ScoreResponse
  | .obj _ => .ok ⟨⟩
  | _ => .error "an object was expected"

/-- The encoding of a score response decodes to it. -/
theorem scoreResponse_roundtrip (r : ScoreResponse) :
    ScoreResponse.fromJson? (ScoreResponse.toJson r) = .ok r := rfl

/-- An admit response as an object of its rule. -/
def AdmitResponse.toJson (r : AdmitResponse) : Json :=
  Json.mkObj [("rule", encodeOption encodeString r.rule)]

/-- An admit response from its encoding. -/
def AdmitResponse.fromJson? (j : Json) : Except String AdmitResponse := do
  let rule ← j.getObjVal? "rule" >>= decodeOption decodeString
  pure ⟨rule⟩

/-- The encoding of an admit response decodes to it. -/
theorem admitResponse_roundtrip (r : AdmitResponse) :
    AdmitResponse.fromJson? (AdmitResponse.toJson r) = .ok r := by
  have h1 : ((AdmitResponse.toJson r).getObjVal? "rule" >>= decodeOption decodeString) = .ok r.rule :=
    getObjVal?_bind_mkObj (by simp +decide) (by simp)
      (decodeOption_encodeOption string_roundtrip encodeString_ne_null r.rule)
  unfold AdmitResponse.fromJson?
  rw [h1]
  rfl

/-- An evaluate response as the object of its evaluation. -/
def EvaluateResponse.toJson (r : EvaluateResponse) : Json := encodeEvaluation r.evaluation

/-- An evaluate response from the object of an evaluation. -/
def EvaluateResponse.fromJson? (j : Json) : Except String EvaluateResponse :=
  (decodeEvaluation j).map EvaluateResponse.mk

/-- The encoding of an evaluate response decodes to it. -/
theorem evaluateResponse_roundtrip (r : EvaluateResponse) :
    EvaluateResponse.fromJson? (EvaluateResponse.toJson r) = .ok r := by
  simp only [EvaluateResponse.fromJson?, EvaluateResponse.toJson, evaluation_roundtrip, Except.map]

/-- A resume response as the object of its evaluation. -/
def ResumeResponse.toJson (r : ResumeResponse) : Json := encodeEvaluation r.evaluation

/-- A resume response from the object of an evaluation. -/
def ResumeResponse.fromJson? (j : Json) : Except String ResumeResponse :=
  (decodeEvaluation j).map ResumeResponse.mk

/-- The encoding of a resume response decodes to it. -/
theorem resumeResponse_roundtrip (r : ResumeResponse) :
    ResumeResponse.fromJson? (ResumeResponse.toJson r) = .ok r := by
  simp only [ResumeResponse.fromJson?, ResumeResponse.toJson, evaluation_roundtrip, Except.map]

/-- A read response as the object of its study with its relations. -/
def ReadResponse.toJson (r : ReadResponse) : Json := encodeStudyView r.view

/-- A read response from the object of a study with its relations. -/
def ReadResponse.fromJson? (j : Json) : Except String ReadResponse :=
  (decodeStudyView j).map ReadResponse.mk

/-- The encoding of a read response decodes to it. -/
theorem readResponse_roundtrip (r : ReadResponse) :
    ReadResponse.fromJson? (ReadResponse.toJson r) = .ok r := by
  simp only [ReadResponse.fromJson?, ReadResponse.toJson, studyView_roundtrip, Except.map]

/-! ### The tagged forms -/

/-- A request of one of the seven calls. -/
inductive Request
  /-- `Register(spec)`. -/
  | register (r : RegisterRequest)
  /-- `Enroll(study, unit, data)`. -/
  | enroll (r : EnrollRequest)
  /-- `Score(study, unit, arm, value)`. -/
  | score (r : ScoreRequest)
  /-- `Admit(study, unit)`. -/
  | admit (r : AdmitRequest)
  /-- `Evaluate(study, verdicts)`. -/
  | evaluate (r : EvaluateRequest)
  /-- `Resume(study)`. -/
  | resume (r : ResumeRequest)
  /-- `Read(study)`. -/
  | read (r : ReadRequest)
deriving DecidableEq, Repr

/-- A response: what one of the seven calls returns, or a refusal. -/
inductive Response
  /-- What `Register` returns. -/
  | register (r : RegisterResponse)
  /-- What `Enroll` returns. -/
  | enroll (r : EnrollResponse)
  /-- What `Score` returns. -/
  | score (r : ScoreResponse)
  /-- What `Admit` returns. -/
  | admit (r : AdmitResponse)
  /-- What `Evaluate` returns. -/
  | evaluate (r : EvaluateResponse)
  /-- What `Resume` returns. -/
  | resume (r : ResumeResponse)
  /-- What `Read` returns. -/
  | read (r : ReadResponse)
  /-- A refusal. -/
  | refused (e : Error)
deriving DecidableEq, Repr

/-- The call a request makes. -/
def Request.call : Request → Call
  | .register _ => .register
  | .enroll _ => .enroll
  | .score _ => .score
  | .admit _ => .admit
  | .evaluate _ => .evaluate
  | .resume _ => .resume
  | .read _ => .read

/-- The request's object without its tag: the body of its route. -/
def Request.untagged : Request → Json
  | .register r => r.toJson
  | .enroll r => r.toJson
  | .score r => r.toJson
  | .admit r => r.toJson
  | .evaluate r => r.toJson
  | .resume r => r.toJson
  | .read r => r.toJson

/-- A request of the given call from its untagged object. -/
def Request.ofCall? : Call → Json → Except String Request
  | .register, j => (RegisterRequest.fromJson? j).map .register
  | .enroll, j => (EnrollRequest.fromJson? j).map .enroll
  | .score, j => (ScoreRequest.fromJson? j).map .score
  | .admit, j => (AdmitRequest.fromJson? j).map .admit
  | .evaluate, j => (EvaluateRequest.fromJson? j).map .evaluate
  | .resume, j => (ResumeRequest.fromJson? j).map .resume
  | .read, j => (ReadRequest.fromJson? j).map .read

/-- The untagged object of a request, read as a request of its call, is
that request. -/
theorem request_ofCall_untagged (r : Request) : Request.ofCall? r.call r.untagged = .ok r := by
  cases r <;> simp only [Request.ofCall?, Request.call, Request.untagged, Except.map,
    registerRequest_roundtrip, enrollRequest_roundtrip, scoreRequest_roundtrip,
    admitRequest_roundtrip, evaluateRequest_roundtrip, resumeRequest_roundtrip,
    readRequest_roundtrip]

/-- The tagged form of a request: a one-key object whose key is the name
of its call. -/
def Request.toJson (r : Request) : Json := Json.mkObj [(r.call.name, r.untagged)]

/-- A request from its tagged form: the seven names are tried in the order
of `Call.all`. -/
def Request.fromJson? (j : Json) : Except String Request :=
  match j.getObjVal? "register" with
  | .ok r => (RegisterRequest.fromJson? r).map .register
  | .error _ =>
  match j.getObjVal? "enroll" with
  | .ok r => (EnrollRequest.fromJson? r).map .enroll
  | .error _ =>
  match j.getObjVal? "score" with
  | .ok r => (ScoreRequest.fromJson? r).map .score
  | .error _ =>
  match j.getObjVal? "admit" with
  | .ok r => (AdmitRequest.fromJson? r).map .admit
  | .error _ =>
  match j.getObjVal? "evaluate" with
  | .ok r => (EvaluateRequest.fromJson? r).map .evaluate
  | .error _ =>
  match j.getObjVal? "resume" with
  | .ok r => (ResumeRequest.fromJson? r).map .resume
  | .error _ =>
  match j.getObjVal? "read" with
  | .ok r => (ReadRequest.fromJson? r).map .read
  | .error _ => .error "a request was expected as an object keyed by the name of its call"

/-- The tagged form of a request decodes to it. -/
theorem request_roundtrip (r : Request) : Request.fromJson? (Request.toJson r) = .ok r := by
  cases r <;> simp +decide only [Request.toJson, Request.call, Call.name, Request.untagged,
    Request.fromJson?, getObjVal?_mkObj_single, getObjVal?_mkObj_single_ne, Except.map,
    registerRequest_roundtrip, enrollRequest_roundtrip, scoreRequest_roundtrip,
    admitRequest_roundtrip, evaluateRequest_roundtrip, resumeRequest_roundtrip,
    readRequest_roundtrip]

/-- The response's object without its tag: the body of its route, or the
error object. -/
def Response.untagged : Response → Json
  | .register r => r.toJson
  | .enroll r => r.toJson
  | .score r => r.toJson
  | .admit r => r.toJson
  | .evaluate r => r.toJson
  | .resume r => r.toJson
  | .read r => r.toJson
  | .refused e => e.toJson

/-- The tag of a response: the name of its call, or `refused`. -/
def Response.tag : Response → String
  | .register _ => "register"
  | .enroll _ => "enroll"
  | .score _ => "score"
  | .admit _ => "admit"
  | .evaluate _ => "evaluate"
  | .resume _ => "resume"
  | .read _ => "read"
  | .refused _ => "refused"

/-- The tagged form of a response: a one-key object whose key is its
tag. -/
def Response.toJson (r : Response) : Json := Json.mkObj [(r.tag, r.untagged)]

/-- A response from its tagged form: the seven names are tried in the order
of `Call.all`, then `refused`. -/
def Response.fromJson? (j : Json) : Except String Response :=
  match j.getObjVal? "register" with
  | .ok r => (RegisterResponse.fromJson? r).map .register
  | .error _ =>
  match j.getObjVal? "enroll" with
  | .ok r => (EnrollResponse.fromJson? r).map .enroll
  | .error _ =>
  match j.getObjVal? "score" with
  | .ok r => (ScoreResponse.fromJson? r).map .score
  | .error _ =>
  match j.getObjVal? "admit" with
  | .ok r => (AdmitResponse.fromJson? r).map .admit
  | .error _ =>
  match j.getObjVal? "evaluate" with
  | .ok r => (EvaluateResponse.fromJson? r).map .evaluate
  | .error _ =>
  match j.getObjVal? "resume" with
  | .ok r => (ResumeResponse.fromJson? r).map .resume
  | .error _ =>
  match j.getObjVal? "read" with
  | .ok r => (ReadResponse.fromJson? r).map .read
  | .error _ =>
  match j.getObjVal? "refused" with
  | .ok e => (Error.fromJson? e).map .refused
  | .error _ => .error "a response was expected as an object keyed by the name of its call or refused"

/-- The tagged form of a response decodes to it. -/
theorem response_roundtrip (r : Response) : Response.fromJson? (Response.toJson r) = .ok r := by
  cases r <;> simp +decide only [Response.toJson, Response.tag, Response.untagged,
    Response.fromJson?, getObjVal?_mkObj_single, getObjVal?_mkObj_single_ne, Except.map,
    registerResponse_roundtrip, enrollResponse_roundtrip, scoreResponse_roundtrip,
    admitResponse_roundtrip, evaluateResponse_roundtrip, resumeResponse_roundtrip,
    readResponse_roundtrip, error_roundtrip]

/-! ### Admission of text -/

/-- The bound on the bracket depth of an admitted text. The deepest wire
shape, a `StudyView` holding evaluations holding verdicts, is five levels
deep; the bound leaves room for a transport that wraps a call. -/
def depthBound : Nat := 16

/-- The state of one pass over a text: whether the pass is inside a string
and after a backslash, the bracket depth, and whether it is inside a number
token. -/
structure Scan where
  /-- Inside a string literal. -/
  inString : Bool := false
  /-- After a backslash inside a string literal. -/
  escaped : Bool := false
  /-- The number of open brackets and braces. -/
  depth : Nat := 0
  /-- Inside a number token. -/
  inNumber : Bool := false

/-- One character of the pass: `none` when the text is refused. Inside a
string only the closing quote and escapes matter; outside, a bracket or
brace deepens or shallows, a digit or a minus sign starts a number token,
and a fraction or exponent inside a number token refuses the text, as does
a depth above `depthBound`. -/
def Scan.step (s : Scan) (c : Char) : Option Scan :=
  if s.inString then
    if s.escaped then some { s with escaped := false }
    else if c = '\\' then some { s with escaped := true }
    else if c = '"' then some { s with inString := false }
    else some s
  else if c = '"' then some { s with inString := true, inNumber := false }
  else if c = '{' ∨ c = '[' then
    if depthBound ≤ s.depth then none
    else some { s with depth := s.depth + 1, inNumber := false }
  else if c = '}' ∨ c = ']' then some { s with depth := s.depth - 1, inNumber := false }
  else if c.isDigit ∨ c = '-' then some { s with inNumber := true }
  else if s.inNumber ∧ (c = '.' ∨ c = 'e' ∨ c = 'E') then none
  else some { s with inNumber := false }

/-- Whether a text is admitted to the parser: no bracket depth above
`depthBound` and no fraction or exponent in a number token, decided in one
pass that tracks string literals and their escapes. Every number the service
reads is a natural written in digits, and the toolchain's parser recurses
without a depth bound and expands a positive exponent into its digits, so a
text refused here would cost the parser stack or memory in proportion to its
nesting or its exponent rather than to its length. -/
def admissible (t : String) : Bool :=
  (t.foldl (fun (acc : Option Scan) c => acc.bind fun s => s.step c) (some {})).isSome

/-- The parse of an admitted text: the toolchain's parse when `admissible`,
otherwise a refusal naming the reason. -/
def parseAdmitted (t : String) : Except String Json :=
  if admissible t then Json.parse t
  else .error "the text exceeds the bracket depth bound or carries a fraction or exponent in a number"

/-! ### Text -/

/-- The text of a request: the compressed rendering of its tagged form. -/
def Request.toText (r : Request) : String := (Request.toJson r).compress

/-- A request from the text of its tagged form, admitted by `admissible`. -/
def Request.ofText? (t : String) : Except String Request := parseAdmitted t >>= Request.fromJson?

/-- The text of a response: the compressed rendering of its tagged form. -/
def Response.toText (r : Response) : String := (Response.toJson r).compress

/-- A response from the text of its tagged form, admitted by `admissible`. -/
def Response.ofText? (t : String) : Except String Response := parseAdmitted t >>= Response.fromJson?

end Savi.Service
