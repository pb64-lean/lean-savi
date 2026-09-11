import Savi.Core.Basic
import Savi.Spec.Study

/-!
# Canonical serialization

A deterministic byte encoding of the values the runtime digests: naturals,
integers, rationals, booleans, strings, digests, lists, optional values,
per-unit inputs, verdicts and the study specification. Every encoding is
self-delimiting, a length-prefixed byte string `<decimal length>:<bytes>` or a
concatenation of such, so that a concatenation of encodings is read back
uniquely and the
digest of a list of inputs identifies the list up to a collision of the
digest primitive. Collision freedom of the primitive is the named modeling
assumption wherever an equality of digests stands for an equality of
prefixes.
-/

namespace Savi.Canonical

/-- A length-prefixed byte string: the decimal byte count, a colon, and the
bytes. -/
def bytes (b : ByteArray) : ByteArray := (toString b.size).toUTF8 ++ ":".toUTF8 ++ b

/-- A string: its UTF-8 bytes, length-prefixed. -/
def string (s : String) : ByteArray := bytes s.toUTF8

/-- A natural number: the string of its decimal digits. -/
def nat (n : Nat) : ByteArray := string (toString n)

/-- An integer: the string of its decimal digits, signed when negative. -/
def int (i : Int) : ByteArray := string (toString i)

/-- A rational: the string `numerator/denominator` of its reduced form, whose
denominator is positive. -/
def rat (q : Rat) : ByteArray := string (toString q.num ++ "/" ++ toString q.den)

/-- A boolean: the string `1` or `0`. -/
def bool (b : Bool) : ByteArray := string (if b then "1" else "0")

/-- A digest: its 32 bytes, length-prefixed. -/
def digest (d : Digest) : ByteArray := bytes d.bytes

/-- A list: its length, then the encodings of its elements in order. -/
def list {α : Type} (f : α → ByteArray) (l : List α) : ByteArray :=
  nat l.length ++ (l.map f).foldl (· ++ ·) ByteArray.empty

/-- An optional value: the string `none`, or the string `some` followed by the
encoding of the value. -/
def option {α : Type} (f : α → ByteArray) : Option α → ByteArray
  | none => string "none"
  | some a => string "some" ++ f a

/-- An arm, by name. -/
def arm : Arm → ByteArray
  | .baseline => string "baseline"
  | .candidate => string "candidate"

/-- A design, by name. -/
def design : Design → ByteArray
  | .direct => string "direct"
  | .scored => string "scored"
  | .paired => string "paired"
  | .assigned => string "assigned"

/-- A per-unit input: the name of its constructor, then its fields in
order. -/
def input : Input → ByteArray
  | .direct e => string "direct" ++ rat e
  | .scored d => string "scored" ++ rat d
  | .paired d => string "paired" ++ rat d
  | .assigned a p d => string "assigned" ++ arm a ++ rat p ++ rat d

/-- An accepted prefix: the list of its per-unit inputs. -/
def inputs (pre : List Input) : ByteArray := list input pre

/-- A verdict: the condition name, whether it holds, and the digest of what
the host evaluated. -/
def verdict (v : Verdict) : ByteArray := string v.name ++ bool v.holds ++ digest v.inputsDigest

/-- A selection: `all`, or `ratio` with its ratio. -/
def selection : Selection → ByteArray
  | .all => string "all"
  | .ratio p => string "ratio" ++ rat p

/-- An allocation: `fixed` with its propensity, or `adaptive` with its
floor. -/
def allocation : Allocation → ByteArray
  | .fixed c => string "fixed" ++ rat c
  | .adaptive f => string "adaptive" ++ rat f

/-- An exclusion scope, by name. -/
def exclusionScope : ExclusionScope → ByteArray
  | .enrollment => string "enrollment"
  | .baselineOutcome => string "baselineOutcome"

/-- An exclusion rule: its name and its scope. -/
def exclusionRule (r : ExclusionRule) : ByteArray := string r.name ++ exclusionScope r.scope

/-- A condition: its name and its statement. -/
def condition (c : Condition) : ByteArray := string c.name ++ string c.statement

/-- A stake policy: `constantGrid` with its exponents, or `predictable` with
its name and digest. -/
def stakePolicy : StakePolicy → ByteArray
  | .constantGrid exponents => string "constantGrid" ++ list nat exponents
  | .predictable name d => string "predictable" ++ string name ++ digest d

/-- An account identity: its text. -/
def accountId (a : AccountId) : ByteArray := string a.value

/-- A study specification: its thirteen fields in declaration order. -/
def studySpec (s : StudySpec) : ByteArray :=
  design s.design ++ rat s.bound ++ rat s.margin ++ rat s.alpha ++ nat s.minAdmitted ++
    nat s.maxAdmitted ++ stakePolicy s.stakes ++ selection s.selection ++
    option allocation s.allocation ++ list exclusionRule s.exclusions ++
    list condition s.conditions ++ digest s.scoreDigest ++ option accountId s.budgetAccount

end Savi.Canonical
