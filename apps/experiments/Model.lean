import Savi.Store.Json
import Savi.Runtime.InMemory

/-! The deliberately small experiment HTTP contract and its exact-value codecs. -/

namespace Experiments

open Lean (Json)
open Savi

structure Reply where
  status : Nat
  json : Json
  allow : Option String := none

def failure (status : Nat) (code message : String) : Reply :=
  { status, json := Json.mkObj [("error", Json.mkObj [("code", .str code), ("message", .str message)])] }

def methodNotAllowed (allowed message : String) : Reply :=
  { failure 405 "method_not_allowed" message with allow := some allowed }

def ok (j : Json) : Reply := { status := 200, json := j }

def rationalText (q : Rat) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

def rationalJson (q : Rat) : Json := .str (rationalText q)

def naturalJson (n : Nat) : Json := Savi.Store.Json.encodeNat n

private def maxJsonDepth : Nat := 128

private structure JsonScan where
  depth : Nat := 0
  inString : Bool := false
  escaped : Bool := false
  inNumber : Bool := false
  tokenLength : Nat := 0
  mantissaDigits : Nat := 0
  inExponent : Bool := false
  exponentMagnitude : Nat := 0

private def numericChar (c : Char) : Bool :=
  c.isDigit || c = '-' || c = '+' || c = '.' || c = 'e' || c = 'E'

private def scanNumber (state : JsonScan) (c : Char) : Except String JsonScan := do
  let length := state.tokenLength + 1
  if length > 256 then throw "JSON numeric tokens must contain at most 256 characters"
  let digits := state.mantissaDigits + if c.isDigit && !state.inExponent then 1 else 0
  if digits > 128 then throw "JSON numbers must contain at most 128 mantissa digits"
  let exponent := if c.isDigit && state.inExponent then
      state.exponentMagnitude * 10 + (c.toNat - '0'.toNat)
    else state.exponentMagnitude
  if exponent > 64 then throw "JSON numeric exponents must be between -64 and 64"
  pure { state with
    inNumber := true
    tokenLength := length
    mantissaDigits := digits
    inExponent := state.inExponent || c = 'e' || c = 'E'
    exponentMagnitude := exponent }

private def scanJson (state : JsonScan) (c : Char) : Except String JsonScan := do
  if state.inString then
    if state.escaped then return { state with escaped := false }
    if c = '\\' then return { state with escaped := true }
    if c = '"' then return { state with inString := false }
    return state
  if state.inNumber && numericChar c then return ← scanNumber state c
  let state := { state with
    inNumber := false
    tokenLength := 0
    mantissaDigits := 0
    inExponent := false
    exponentMagnitude := 0 }
  if c = '"' then return { state with inString := true }
  if c.isDigit || c = '-' then return ← scanNumber state c
  if c = '{' || c = '[' then
    if state.depth ≥ maxJsonDepth then throw "JSON nesting must not exceed 128 levels"
    return { state with depth := state.depth + 1 }
  if c = '}' || c = ']' then return { state with depth := state.depth - 1 }
  pure state

/-- Checks nesting and numeric resource bounds before Lean expands JSON exponents.
The ordinary parser then validates the complete JSON grammar. Strings, including
escaped quotes and backslashes, do not contribute numeric tokens or nesting. -/
def parseJson (source : String) : Except String Json := do
  let _ ← source.toList.foldlM scanJson ({} : JsonScan)
  Json.parse source

/-- Canonicalizes numeric zeros throughout a parameter tree within the JSON nesting limit. -/
def normalizeJson (j : Json) : Json := go maxJsonDepth j
where
  go : Nat → Json → Json
    | _, .num n => .num (if n.mantissa == 0 then .fromNat 0 else n)
    | depth + 1, .arr values => .arr (values.map (go depth))
    | depth + 1, .obj fields => .obj (fields.map fun _ v => go depth v)
    | _, value => value

private def numberEquivalent (a b : Lean.JsonNumber) : Bool :=
  if a.exponent > 256 || b.exponent > 256 || (toString a.mantissa).length > 256 ||
      (toString b.mantissa).length > 256 then false
  else a.mantissa * (10 ^ b.exponent : Int) == b.mantissa * (10 ^ a.exponent : Int)

private def equivalentJson : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .str a, .str b => a == b
  | _ + 1, .num a, .num b => numberEquivalent a b
  | n + 1, .arr a, .arr b =>
      a.size == b.size && (a.toList.zip b.toList).all fun (x, y) => equivalentJson n x y
  | n + 1, .obj a, .obj b =>
      let xs := a.toList
      let ys := b.toList
      xs.length == ys.length && (xs.zip ys).all fun (x, y) =>
        x.1 == y.1 && equivalentJson n x.2 y.2
  | _ + 1, _, _ => false

/-- Equality of bounded parameter trees compares JSON numbers by exact value,
so PostgreSQL's decimal normalization does not change registration identity. -/
def jsonEquivalent (a b : Json) : Bool := equivalentJson maxJsonDepth a b

private def inputRat (numerator : Int) (denominator : Nat) : Except String Rat := do
  if denominator = 0 then throw "rational denominator must be positive"
  let q := mkRat numerator denominator
  if q.den > 10 ^ 18 then throw "reduced rational denominator must be at most 10^18"
  if q.num.natAbs ≥ 10 ^ 64 then throw "reduced rational numerator must have at most 64 digits"
  pure q

private def numberRat (n : Lean.JsonNumber) : Except String Rat := do
  if n.exponent > 64 || n.mantissa.natAbs ≥ 10 ^ 128 then
    throw "decimal rational inputs must have at most 128 mantissa digits and 64 decimal places"
  inputRat n.mantissa (10 ^ n.exponent)

/-- Decodes exact decimal numbers and integer fraction strings with a reduced denominator
at most `10^18` and an absolute reduced numerator of at most 64 decimal digits. -/
def decodeRat (j : Json) : Except String Rat := do
  match j with
  | .num n => numberRat n
  | .str s =>
    if s.length > 256 then throw "rational string is too long"
    match s.splitOn "/" with
    | [n, d] =>
      match n.toInt?, d.toNat? with
      | some n, some d => inputRat n d
      | _, _ => throw "expected an integer numerator and positive integer denominator"
    | [_] =>
      match parseJson s with
      | .ok (.num n) => numberRat n
      | _ => throw "expected an exact decimal or integer fraction"
    | _ => throw "expected an exact decimal or integer fraction"
  | _ => throw "expected a JSON number or exact rational string"

def onlyFields (j : Json) (allowed : List String) : Except String Unit := do
  let fields ← j.getObj?
  for (k, _) in fields.toList do
    unless allowed.contains k do throw s!"unsupported field: {k}"

def fieldString (j : Json) (key : String) : Except String String := do
  (← j.getObjVal? key).getStr?

def nameValid (s : String) : Bool :=
  2 ≤ s.length && s.length ≤ 100 && s.toList.all fun c =>
    c.toNat < 128 && (c.isAlphanum || c = '_' || c = '-' || c = '.')

def checkedName (s : String) : Except String String :=
  if nameValid s then .ok s else
    .error "names require 2..100 ASCII letters, digits, underscores, hyphens, or periods"

def parseUser (j : Json) : Except String UnitId := do
  onlyFields j ["userID"]
  let id ← fieldString j "userID"
  if id.isEmpty || id.length > 256 || id.contains '\x00' then
    throw "userID must contain 1..256 characters without NUL"
  pure ⟨id⟩

def optionalRat (j : Json) (key : String) (fallback : Rat) : Except String Rat :=
  match j.getObjVal? key with
  | .error _ => .ok fallback
  | .ok v => decodeRat v

def optionalNat (j : Json) (key : String) (fallback : Nat) : Except String Nat :=
  match j.getObjVal? key with
  | .error _ => .ok fallback
  | .ok v => Savi.Store.Json.decodeNat v

def scoreDigest : Digest := Digest.ofBytes "savi-experiments:finalized-scalar:v1".toUTF8

def host : Host Rat :=
  { valuation :=
      { digest := scoreDigest
        value := fun x => x
        excludeAtEnrollment := fun _ => none
        excludeByBaseline := fun _ => none }
    stakeRule := none }

structure Create where
  name : String
  metricName : String
  baseline : Json
  candidate : Json
  spec : StudySpec

/-- PostgreSQL JSON strings cannot contain NUL; deeply nested parameters are refused. -/
def validParameters : Nat → Json → Bool
  | 0, _ => false
  | _ + 1, .str s => !s.contains '\x00'
  | _ + 1, .num n => n.exponent ≤ 256 && (toString n.mantissa).length ≤ 256
  | n + 1, .arr values => values.all (validParameters n)
  | n + 1, .obj fields => fields.toList.all fun (k, v) =>
      !k.contains '\x00' && validParameters n v
  | _ + 1, _ => true

def parseCreate (j : Json) : Except String Create := do
  onlyFields j ["name", "metricName", "baseline", "candidate", "bound", "margin", "alpha",
    "minAdmitted", "maxAdmitted"]
  let name ← checkedName (← fieldString j "name")
  let metricName ← checkedName (← fieldString j "metricName")
  let baseline ← j.getObjVal? "baseline"
  let candidate ← j.getObjVal? "candidate"
  let _ ← baseline.getObj?
  let _ ← candidate.getObj?
  unless validParameters maxJsonDepth baseline && validParameters maxJsonDepth candidate do
    throw "variant parameters must not contain NUL or exceed 128 nested levels"
  let spec : StudySpec :=
    { design := .assigned
      bound := ← optionalRat j "bound" 1
      margin := ← optionalRat j "margin" 0
      alpha := ← optionalRat j "alpha" (1 / 20)
      minAdmitted := ← optionalNat j "minAdmitted" 1
      maxAdmitted := ← optionalNat j "maxAdmitted" 1000
      stakes := .constantGrid [0, 1, 2, 3]
      selection := .all, allocation := some (.fixed (1 / 2))
      exclusions := [], conditions := [], scoreDigest := scoreDigest, budgetAccount := none }
  spec.validate
  if spec.maxAdmitted ≥ 2 ^ 63 then throw "maxAdmitted exceeds the database count range"
  pure ⟨name, metricName, baseline, candidate, spec⟩

structure Catalog where
  id : StudyId
  name : String
  metricName : String
  baseline : Json
  candidate : Json

def catalogJson (c : Catalog) : Json := Json.mkObj
  [("id", .str c.id.value), ("name", .str c.name), ("metricName", .str c.metricName),
   ("baseline", c.baseline), ("candidate", c.candidate)]

def parseCatalog (j : Json) : Except String Catalog := do
  pure ⟨⟨← fieldString j "id"⟩, ← fieldString j "name", ← fieldString j "metricName",
    ← j.getObjVal? "baseline", ← j.getObjVal? "candidate"⟩

def parseConfig (j : Json) : Except String (String × UnitId) := do
  onlyFields j ["configName", "user"]
  pure (← checkedName (← fieldString j "configName"), ← parseUser (← j.getObjVal? "user"))

structure Event where
  configName : String
  metricName : String
  unit : UnitId
  value : Rat

def parseEvent (j : Json) : Except String Event := do
  onlyFields j ["eventName", "user", "value", "metadata"]
  let metadata ← j.getObjVal? "metadata"
  onlyFields metadata ["configName", "finalized"]
  unless (← metadata.getObjVal? "finalized") == Json.bool true do
    throw "metadata.finalized must be true: events are completed per-unit outcomes"
  pure ⟨← checkedName (← fieldString metadata "configName"),
    ← checkedName (← fieldString j "eventName"), ← parseUser (← j.getObjVal? "user"),
    ← decodeRat (← j.getObjVal? "value")⟩

def parseEvents (j : Json) : Except String (List Event) := do
  onlyFields j ["events"]
  let events ← (← j.getObjVal? "events").getArr?
  if events.isEmpty || events.size > 100 then throw "events must contain 1..100 finalized outcomes"
  let rows ← events.toList.mapM parseEvent
  let first :: _ := rows | throw "events must not be empty"
  let name := first.configName
  unless rows.all (fun e => e.configName == name) do
    throw "one atomic event batch must refer to one experiment"
  pure rows

def armName : Arm → String
  | .baseline => "baseline"
  | .candidate => "candidate"

def decisionName : Decision → String
  | .continue => "continue"
  | .rejectNull => "rejectNull"
  | .vetoed _ => "vetoed"
  | .exhausted => "exhausted"

end Experiments
