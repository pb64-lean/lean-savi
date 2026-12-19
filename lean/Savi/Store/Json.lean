import Lean.Data.Json
import Std.Data.TreeMap.Raw.Lemmas
import Savi.Store.Decimal
import Savi.Store.Hex
import Savi.Store.JsonText
import Savi.Spec.Study

/-!
# The specification as JSON

The `specification` column holds the registered `StudySpec` as a JSON
object: named keys, rationals as objects of decimal numerator and
denominator strings, digests as 64 lowercase hexadecimal digits, natural
numbers as JSON numbers, and each closed set by its constructor name. The
encoders produce a `Lean.Json` value and the decoders consume one, and the
round trip is proved at that level. The text forms `specToText` and
`specOfText?` print and parse through `Savi.Store.JsonText`, whose parser is
total, so the round trip is proved through the text as well.
-/

namespace Savi.Store.Json

open Lean (Json)

/-! ### Object lookup -/

/-- Looking up a key of an object built from pairs with distinct keys finds
the value paired with it. -/
theorem getObjVal?_mkObj {l : List (String × Json)} {k : String} {v : Json}
    (hd : (l.map Prod.fst).Pairwise (· ≠ ·)) (hm : (k, v) ∈ l) :
    (Json.mkObj l).getObjVal? k = .ok v := by
  have hpw : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) :=
    (List.pairwise_map (f := Prod.fst) (R := fun a b => ¬ compare a b = .eq)).mp
      (hd.imp fun h heq => h (Std.LawfulEqOrd.eq_of_compare heq))
  have hl : (Std.TreeMap.Raw.ofList l compare).get? k = some v :=
    Std.TreeMap.Raw.getElem?_ofList_of_mem (k := k) (by simp) hpw hm
  simp only [Json.mkObj, Json.getObjVal?, hl]
  rfl

/-- Looking up a key absent from the pairs an object was built from fails. -/
theorem getObjVal?_mkObj_absent {l : List (String × Json)} {k : String}
    (hk : (l.map Prod.fst).contains k = false) :
    (Json.mkObj l).getObjVal? k = .error s!"property not found: {k}" := by
  have hl : (Std.TreeMap.Raw.ofList l compare).get? k = none :=
    Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false hk
  simp only [Json.mkObj, Json.getObjVal?, hl]
  rfl

/-! ### Scalars -/

/-- A natural number as a JSON number. -/
def encodeNat (n : Nat) : Json := .num ⟨Int.ofNat n, 0⟩

/-- A natural number from a JSON number without a fractional part. -/
def decodeNat : Json → Except String Nat
  | .num ⟨.ofNat n, 0⟩ => .ok n
  | _ => .error "a natural number was expected"

/-- The encoding of a natural number decodes to it. -/
theorem decodeNat_encodeNat (n : Nat) : decodeNat (encodeNat n) = .ok n := rfl

/-- A rational as an object of decimal denominator and numerator strings,
in key order. -/
def encodeRat (q : Rat) : Json :=
  Json.mkObj [("den", .str (String.ofList (Pg.natDigits q.den))), ("num", .str (Decimal.string q.num))]

/-- A rational from an object of decimal numerator and denominator strings
with a positive denominator. -/
def decodeRat (j : Json) : Except String Rat :=
  match j.getObjVal? "num", j.getObjVal? "den" with
  | .ok (.str n), .ok (.str d) =>
    match Decimal.parse? n, Decimal.nat? d.toList with
    | some n, some d =>
      if 0 < d then .ok (mkRat n d) else .error "the denominator must be positive"
    | _, _ => .error "a rational was expected as decimal numerator and denominator strings"
  | _, _ => .error "a rational was expected as decimal numerator and denominator strings"

/-- The encoding of a rational decodes to it. -/
theorem decodeRat_encodeRat (q : Rat) : decodeRat (encodeRat q) = .ok q := by
  have hnum : (encodeRat q).getObjVal? "num" = .ok (.str (Decimal.string q.num)) :=
    getObjVal?_mkObj (by decide : (["den", "num"] : List String).Pairwise (· ≠ ·)) (by simp)
  have hden : (encodeRat q).getObjVal? "den" = .ok (.str (String.ofList (Pg.natDigits q.den))) :=
    getObjVal?_mkObj (by decide : (["den", "num"] : List String).Pairwise (· ≠ ·)) (by simp)
  unfold decodeRat
  rw [hnum, hden]
  simp only [Decimal.parse?_string, String.toList_ofList, Decimal.nat?_natDigits]
  rw [ite_eq_left q.den_pos, Rat.mkRat_self]

/-- A digest as 64 lowercase hexadecimal digits. -/
def encodeDigest (d : Digest) : Json := .str d.toHexString

/-- A digest from 64 hexadecimal digits. -/
def decodeDigest : Json → Except String Digest
  | .str s =>
    match Digest.ofHexString? s with
    | some d => .ok d
    | none => .error "a digest was expected as 64 hexadecimal digits"
  | _ => .error "a digest was expected as 64 hexadecimal digits"

/-- The encoding of a digest decodes to it. -/
theorem decodeDigest_encodeDigest (d : Digest) : decodeDigest (encodeDigest d) = .ok d := by
  simp only [encodeDigest, decodeDigest, Digest.ofHexString?_toHexString]

/-- A design by its name. -/
def encodeDesign : Design → Json
  | .direct => .str "direct"
  | .scored => .str "scored"
  | .paired => .str "paired"
  | .assigned => .str "assigned"

/-- A design from its name. -/
def decodeDesign : Json → Except String Design
  | .str "direct" => .ok .direct
  | .str "scored" => .ok .scored
  | .str "paired" => .ok .paired
  | .str "assigned" => .ok .assigned
  | _ => .error "a design name was expected"

/-- The encoding of a design decodes to it. -/
theorem decodeDesign_encodeDesign (d : Design) : decodeDesign (encodeDesign d) = .ok d := by
  cases d <;> rfl

/-- An account identity as its text. -/
def encodeAccountId (a : AccountId) : Json := .str a.value

/-- An account identity from its text. -/
def decodeAccountId : Json → Except String AccountId
  | .str s => .ok ⟨s⟩
  | _ => .error "an account identity was expected as text"

/-- The encoding of an account identity decodes to it. -/
theorem decodeAccountId_encodeAccountId (a : AccountId) :
    decodeAccountId (encodeAccountId a) = .ok a := rfl

/-! ### Lists and optional values -/

/-- A list as a JSON array of the encodings of its elements. -/
def encodeList {α : Type} (f : α → Json) (l : List α) : Json := .arr (l.map f).toArray

/-- The elements of an array decoded in order; the first failure is the
result. -/
def decodeElems {α : Type} (dec : Json → Except String α) : List Json → Except String (List α)
  | [] => .ok []
  | j :: rest =>
    match dec j, decodeElems dec rest with
    | .ok a, .ok l => .ok (a :: l)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- A list from a JSON array. -/
def decodeList {α : Type} (dec : Json → Except String α) : Json → Except String (List α)
  | .arr a => decodeElems dec a.toList
  | _ => .error "an array was expected"

/-- The encodings of the elements of a list decode to them. -/
theorem decodeElems_map {α : Type} {f : α → Json} {dec : Json → Except String α}
    (h : ∀ x, dec (f x) = .ok x) (l : List α) : decodeElems dec (l.map f) = .ok l := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [decodeElems, h, ih]

/-- The encoding of a list decodes to it when the encoding of every element
decodes to that element. -/
theorem decodeList_encodeList {α : Type} {f : α → Json} {dec : Json → Except String α}
    (h : ∀ x, dec (f x) = .ok x) (l : List α) : decodeList dec (encodeList f l) = .ok l := by
  simp only [encodeList, decodeList]
  exact decodeElems_map h l

/-- An optional value as `null` or the encoding of the value. -/
def encodeOption {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a

/-- An optional value from `null` or the encoding of a value. -/
def decodeOption {α : Type} (dec : Json → Except String α) : Json → Except String (Option α)
  | .null => .ok none
  | j => (dec j).map some

/-- The encoding of an optional value decodes to it when the encoding of a
value is never `null` and decodes to that value. -/
theorem decodeOption_encodeOption {α : Type} {f : α → Json} {dec : Json → Except String α}
    (h : ∀ x, dec (f x) = .ok x) (hn : ∀ x, f x ≠ .null) (o : Option α) :
    decodeOption dec (encodeOption f o) = .ok o := by
  cases o with
  | none => rfl
  | some a =>
    have ha := h a
    simp only [encodeOption]
    rcases hf : f a with _ | b | n | s | arr | obj
    · exact absurd hf (hn a)
    all_goals (rw [hf] at ha; simp [decodeOption, ha, Except.map])

/-! ### The specification's parts -/

/-- A stake policy: `constantGrid` with its exponents, or `predictable` with
its digest and name, in key order. -/
def encodeStakePolicy : StakePolicy → Json
  | .constantGrid exponents => Json.mkObj [("constantGrid", encodeList encodeNat exponents)]
  | .predictable name d =>
    Json.mkObj [("predictable", Json.mkObj [("digest", encodeDigest d), ("name", .str name)])]

/-- A stake policy from an object containing exactly one of the policy keys. -/
def decodeStakePolicy (j : Json) : Except String StakePolicy :=
  match j.getObjVal? "constantGrid", j.getObjVal? "predictable" with
  | .ok g, .error _ => (decodeList decodeNat g).map .constantGrid
  | .error _, .ok p =>
    match p.getObjVal? "name", p.getObjVal? "digest" with
    | .ok (.str name), .ok d => (decodeDigest d).map (.predictable name)
    | _, _ => .error "a predictable stake policy was expected with its name and digest"
  | .ok _, .ok _ => .error "a stake policy cannot be both constantGrid and predictable"
  | .error _, .error _ => .error "a stake policy was expected"

/-- The encoding of a stake policy decodes to it. -/
theorem decodeStakePolicy_encodeStakePolicy (p : StakePolicy) :
    decodeStakePolicy (encodeStakePolicy p) = .ok p := by
  cases p with
  | constantGrid exponents =>
    have hg : (encodeStakePolicy (.constantGrid exponents)).getObjVal? "constantGrid" =
        .ok (encodeList encodeNat exponents) :=
      getObjVal?_mkObj (by decide : (["constantGrid"] : List String).Pairwise (· ≠ ·)) (by simp)
    have hp : (encodeStakePolicy (.constantGrid exponents)).getObjVal? "predictable" =
        .error s!"property not found: {"predictable"}" :=
      getObjVal?_mkObj_absent (by simp)
    unfold decodeStakePolicy
    simp only [hg, hp, decodeList_encodeList decodeNat_encodeNat, Except.map]
  | predictable name d =>
    have hg : (encodeStakePolicy (.predictable name d)).getObjVal? "constantGrid" =
        .error s!"property not found: {"constantGrid"}" :=
      getObjVal?_mkObj_absent (by simp)
    have hp : (encodeStakePolicy (.predictable name d)).getObjVal? "predictable" =
        .ok (Json.mkObj [("digest", encodeDigest d), ("name", .str name)]) :=
      getObjVal?_mkObj (by decide : (["predictable"] : List String).Pairwise (· ≠ ·)) (by simp)
    have hname : (Json.mkObj [("digest", encodeDigest d), ("name", .str name)]).getObjVal? "name" =
        .ok (.str name) :=
      getObjVal?_mkObj (by decide : (["digest", "name"] : List String).Pairwise (· ≠ ·)) (by simp)
    have hdigest :
        (Json.mkObj [("digest", encodeDigest d), ("name", .str name)]).getObjVal? "digest" =
          .ok (encodeDigest d) :=
      getObjVal?_mkObj (by decide : (["digest", "name"] : List String).Pairwise (· ≠ ·)) (by simp)
    unfold decodeStakePolicy
    simp only [hg, hp, hname, hdigest, decodeDigest_encodeDigest, Except.map]

/-- A selection: `all`, or an object with the ratio. -/
def encodeSelection : Selection → Json
  | .all => .str "all"
  | .ratio p => Json.mkObj [("ratio", encodeRat p)]

/-- A selection from its encoding. -/
def decodeSelection : Json → Except String Selection
  | .str "all" => .ok .all
  | j =>
    match j.getObjVal? "ratio" with
    | .ok r => (decodeRat r).map .ratio
    | .error _ => .error "a selection was expected"

/-- The encoding of a selection decodes to it. -/
theorem decodeSelection_encodeSelection (s : Selection) :
    decodeSelection (encodeSelection s) = .ok s := by
  cases s with
  | all => rfl
  | ratio p =>
    have hr : (encodeSelection (.ratio p)).getObjVal? "ratio" = .ok (encodeRat p) :=
      getObjVal?_mkObj (by decide : (["ratio"] : List String).Pairwise (· ≠ ·)) (by simp)
    simp only [encodeSelection, Json.mkObj] at hr ⊢
    simp only [decodeSelection, hr, decodeRat_encodeRat, Except.map]

/-- An allocation: an object with the fixed propensity or with the adaptive
floor. -/
def encodeAllocation : Allocation → Json
  | .fixed c => Json.mkObj [("fixed", encodeRat c)]
  | .adaptive f => Json.mkObj [("adaptive", encodeRat f)]

/-- An allocation from an object containing exactly one of the allocation keys. -/
def decodeAllocation (j : Json) : Except String Allocation :=
  match j.getObjVal? "fixed", j.getObjVal? "adaptive" with
  | .ok c, .error _ => (decodeRat c).map .fixed
  | .error _, .ok f => (decodeRat f).map .adaptive
  | .ok _, .ok _ => .error "an allocation cannot be both fixed and adaptive"
  | .error _, .error _ => .error "an allocation was expected"

/-- The encoding of an allocation decodes to it. -/
theorem decodeAllocation_encodeAllocation (a : Allocation) :
    decodeAllocation (encodeAllocation a) = .ok a := by
  cases a with
  | fixed c =>
    have hf : (encodeAllocation (.fixed c)).getObjVal? "fixed" = .ok (encodeRat c) :=
      getObjVal?_mkObj (by decide : (["fixed"] : List String).Pairwise (· ≠ ·)) (by simp)
    have ha : (encodeAllocation (.fixed c)).getObjVal? "adaptive" =
        .error s!"property not found: {"adaptive"}" :=
      getObjVal?_mkObj_absent (by simp)
    unfold decodeAllocation
    simp only [hf, ha, decodeRat_encodeRat, Except.map]
  | adaptive f =>
    have hf : (encodeAllocation (.adaptive f)).getObjVal? "fixed" =
        .error s!"property not found: {"fixed"}" :=
      getObjVal?_mkObj_absent (by simp)
    have ha : (encodeAllocation (.adaptive f)).getObjVal? "adaptive" = .ok (encodeRat f) :=
      getObjVal?_mkObj (by decide : (["adaptive"] : List String).Pairwise (· ≠ ·)) (by simp)
    unfold decodeAllocation
    simp only [hf, ha, decodeRat_encodeRat, Except.map]

/-- An exclusion scope by its name. -/
def encodeExclusionScope : ExclusionScope → Json
  | .enrollment => .str "enrollment"
  | .baselineOutcome => .str "baselineOutcome"

/-- An exclusion scope from its name. -/
def decodeExclusionScope : Json → Except String ExclusionScope
  | .str "enrollment" => .ok .enrollment
  | .str "baselineOutcome" => .ok .baselineOutcome
  | _ => .error "an exclusion scope name was expected"

/-- The encoding of an exclusion scope decodes to it. -/
theorem decodeExclusionScope_encodeExclusionScope (s : ExclusionScope) :
    decodeExclusionScope (encodeExclusionScope s) = .ok s := by
  cases s <;> rfl

/-- An exclusion rule: its name and its scope. -/
def encodeExclusionRule (r : ExclusionRule) : Json :=
  Json.mkObj [("name", .str r.name), ("scope", encodeExclusionScope r.scope)]

/-- An exclusion rule from its encoding. -/
def decodeExclusionRule (j : Json) : Except String ExclusionRule :=
  match j.getObjVal? "name", j.getObjVal? "scope" with
  | .ok (.str name), .ok scope => (decodeExclusionScope scope).map fun scope => ⟨name, scope⟩
  | _, _ => .error "an exclusion rule was expected with its name and scope"

/-- The encoding of an exclusion rule decodes to it. -/
theorem decodeExclusionRule_encodeExclusionRule (r : ExclusionRule) :
    decodeExclusionRule (encodeExclusionRule r) = .ok r := by
  have hname : (encodeExclusionRule r).getObjVal? "name" = .ok (.str r.name) :=
    getObjVal?_mkObj (by decide : (["name", "scope"] : List String).Pairwise (· ≠ ·)) (by simp)
  have hscope : (encodeExclusionRule r).getObjVal? "scope" = .ok (encodeExclusionScope r.scope) :=
    getObjVal?_mkObj (by decide : (["name", "scope"] : List String).Pairwise (· ≠ ·)) (by simp)
  unfold decodeExclusionRule
  simp only [hname, hscope, decodeExclusionScope_encodeExclusionScope, Except.map]

/-- A condition: its name and its statement. -/
def encodeCondition (c : Condition) : Json :=
  Json.mkObj [("name", .str c.name), ("statement", .str c.statement)]

/-- A condition from its encoding. -/
def decodeCondition (j : Json) : Except String Condition :=
  match j.getObjVal? "name", j.getObjVal? "statement" with
  | .ok (.str name), .ok (.str statement) => .ok ⟨name, statement⟩
  | _, _ => .error "a condition was expected with its name and statement"

/-- The encoding of a condition decodes to it. -/
theorem decodeCondition_encodeCondition (c : Condition) :
    decodeCondition (encodeCondition c) = .ok c := by
  have hname : (encodeCondition c).getObjVal? "name" = .ok (.str c.name) :=
    getObjVal?_mkObj (by decide : (["name", "statement"] : List String).Pairwise (· ≠ ·)) (by simp)
  have hstatement : (encodeCondition c).getObjVal? "statement" = .ok (.str c.statement) :=
    getObjVal?_mkObj (by decide : (["name", "statement"] : List String).Pairwise (· ≠ ·)) (by simp)
  unfold decodeCondition
  rw [hname, hstatement]

/-- The encoding of an allocation is never `null`. -/
theorem encodeAllocation_ne_null (a : Allocation) : encodeAllocation a ≠ .null := by
  cases a <;> simp [encodeAllocation, Json.mkObj]

/-- The encoding of an account identity is never `null`. -/
theorem encodeAccountId_ne_null (a : AccountId) : encodeAccountId a ≠ .null := by
  simp [encodeAccountId]

/-! ### The specification -/

/-- The thirteen fields of a specification, keyed by name in key order. -/
def fields (s : StudySpec) : List (String × Json) :=
  [("allocation", encodeOption encodeAllocation s.allocation),
   ("alpha", encodeRat s.alpha),
   ("bound", encodeRat s.bound),
   ("budgetAccount", encodeOption encodeAccountId s.budgetAccount),
   ("conditions", encodeList encodeCondition s.conditions),
   ("design", encodeDesign s.design),
   ("exclusions", encodeList encodeExclusionRule s.exclusions),
   ("margin", encodeRat s.margin),
   ("maxAdmitted", encodeNat s.maxAdmitted),
   ("minAdmitted", encodeNat s.minAdmitted),
   ("scoreDigest", encodeDigest s.scoreDigest),
   ("selection", encodeSelection s.selection),
   ("stakes", encodeStakePolicy s.stakes)]

/-- The keys of the specification's fields, in key order. -/
def keys : List String :=
  ["allocation", "alpha", "bound", "budgetAccount", "conditions", "design", "exclusions", "margin",
   "maxAdmitted", "minAdmitted", "scoreDigest", "selection", "stakes"]

/-- The keys are distinct. -/
theorem keys_distinct : keys.Pairwise (· ≠ ·) := by decide

/-- The keys of the fields are `keys`. -/
theorem fields_keys (s : StudySpec) : (fields s).map Prod.fst = keys := rfl

/-- A specification as an object of its thirteen fields. -/
def encodeStudySpec (s : StudySpec) : Json := Json.mkObj (fields s)

/-- Looking up a field of the encoding of a specification finds its
value. -/
theorem getObjVal?_encodeStudySpec (s : StudySpec) {k : String} {v : Json} (hm : (k, v) ∈ fields s) :
    (encodeStudySpec s).getObjVal? k = .ok v :=
  getObjVal?_mkObj (by rw [fields_keys]; exact keys_distinct) hm

/-- Looking up a field of the encoding of a specification and decoding it
yields what the field's value decodes to. -/
theorem field_decodes (s : StudySpec) {α : Type} {k : String} {v : Json}
    {dec : Json → Except String α} {a : α} (hm : (k, v) ∈ fields s) (hd : dec v = .ok a) :
    ((encodeStudySpec s).getObjVal? k >>= dec) = .ok a := by
  rw [getObjVal?_encodeStudySpec s hm]
  exact hd

/-- A specification from its encoding. -/
def decodeStudySpec (j : Json) : Except String StudySpec := do
  let design ← j.getObjVal? "design" >>= decodeDesign
  let bound ← j.getObjVal? "bound" >>= decodeRat
  let margin ← j.getObjVal? "margin" >>= decodeRat
  let alpha ← j.getObjVal? "alpha" >>= decodeRat
  let minAdmitted ← j.getObjVal? "minAdmitted" >>= decodeNat
  let maxAdmitted ← j.getObjVal? "maxAdmitted" >>= decodeNat
  let stakes ← j.getObjVal? "stakes" >>= decodeStakePolicy
  let selection ← j.getObjVal? "selection" >>= decodeSelection
  let allocation ← j.getObjVal? "allocation" >>= decodeOption decodeAllocation
  let exclusions ← j.getObjVal? "exclusions" >>= decodeList decodeExclusionRule
  let conditions ← j.getObjVal? "conditions" >>= decodeList decodeCondition
  let scoreDigest ← j.getObjVal? "scoreDigest" >>= decodeDigest
  let budgetAccount ← j.getObjVal? "budgetAccount" >>= decodeOption decodeAccountId
  pure (StudySpec.mk design bound margin alpha minAdmitted maxAdmitted stakes selection allocation
    exclusions conditions scoreDigest budgetAccount)

/-- The encoding of a specification decodes to it. -/
theorem decodeStudySpec_encodeStudySpec (s : StudySpec) :
    decodeStudySpec (encodeStudySpec s) = .ok s := by
  unfold decodeStudySpec
  rw [field_decodes s (k := "design") (by simp [fields]) (decodeDesign_encodeDesign s.design),
    field_decodes s (k := "bound") (by simp [fields]) (decodeRat_encodeRat s.bound),
    field_decodes s (k := "margin") (by simp [fields]) (decodeRat_encodeRat s.margin),
    field_decodes s (k := "alpha") (by simp [fields]) (decodeRat_encodeRat s.alpha),
    field_decodes s (k := "minAdmitted") (by simp [fields]) (decodeNat_encodeNat s.minAdmitted),
    field_decodes s (k := "maxAdmitted") (by simp [fields]) (decodeNat_encodeNat s.maxAdmitted),
    field_decodes s (k := "stakes") (by simp [fields]) (decodeStakePolicy_encodeStakePolicy s.stakes),
    field_decodes s (k := "selection") (by simp [fields]) (decodeSelection_encodeSelection s.selection),
    field_decodes s (k := "allocation") (by simp [fields])
      (decodeOption_encodeOption decodeAllocation_encodeAllocation encodeAllocation_ne_null
        s.allocation),
    field_decodes s (k := "exclusions") (by simp [fields])
      (decodeList_encodeList decodeExclusionRule_encodeExclusionRule s.exclusions),
    field_decodes s (k := "conditions") (by simp [fields])
      (decodeList_encodeList decodeCondition_encodeCondition s.conditions),
    field_decodes s (k := "scoreDigest") (by simp [fields]) (decodeDigest_encodeDigest s.scoreDigest),
    field_decodes s (k := "budgetAccount") (by simp [fields])
      (decodeOption_encodeOption decodeAccountId_encodeAccountId encodeAccountId_ne_null
        s.budgetAccount)]
  rfl

/-! ### The specification as text

Each encoder has a twin that builds the `JsonText.Value` with the same
members in key order, the order in which `Lean.Json.compress` writes them.
The value converts to the encoding.
-/

open JsonText (Value)

private def ratValue (q : Rat) : Value :=
  .obj [("den", .str (String.ofList (Pg.natDigits q.den))), ("num", .str (Decimal.string q.num))]

private def natValue (n : Nat) : Value := .num (Int.ofNat n)

private def digestValue (d : Digest) : Value := .str d.toHexString

private def designValue : Design → Value
  | .direct => .str "direct"
  | .scored => .str "scored"
  | .paired => .str "paired"
  | .assigned => .str "assigned"

private def accountIdValue (a : AccountId) : Value := .str a.value

private def listValue {α : Type} (f : α → Value) (l : List α) : Value := .arr (l.map f)

private def optionValue {α : Type} (f : α → Value) : Option α → Value
  | none => .null
  | some a => f a

private def stakePolicyValue : StakePolicy → Value
  | .constantGrid exponents => .obj [("constantGrid", listValue natValue exponents)]
  | .predictable name d =>
    .obj [("predictable", .obj [("digest", digestValue d), ("name", .str name)])]

private def selectionValue : Selection → Value
  | .all => .str "all"
  | .ratio p => .obj [("ratio", ratValue p)]

private def allocationValue : Allocation → Value
  | .fixed c => .obj [("fixed", ratValue c)]
  | .adaptive f => .obj [("adaptive", ratValue f)]

private def exclusionScopeValue : ExclusionScope → Value
  | .enrollment => .str "enrollment"
  | .baselineOutcome => .str "baselineOutcome"

private def exclusionRuleValue (r : ExclusionRule) : Value :=
  .obj [("name", .str r.name), ("scope", exclusionScopeValue r.scope)]

private def conditionValue (c : Condition) : Value :=
  .obj [("name", .str c.name), ("statement", .str c.statement)]

private theorem ratValue_toJson (q : Rat) : (ratValue q).toJson = encodeRat q := by
  simp [ratValue, encodeRat, Value.toJson]

private theorem natValue_toJson (n : Nat) : (natValue n).toJson = encodeNat n := by
  simp [natValue, encodeNat, Value.toJson]

private theorem digestValue_toJson (d : Digest) : (digestValue d).toJson = encodeDigest d := by
  simp [digestValue, encodeDigest, Value.toJson]

private theorem designValue_toJson (d : Design) : (designValue d).toJson = encodeDesign d := by
  cases d <;> simp [designValue, encodeDesign, Value.toJson]

private theorem accountIdValue_toJson (a : AccountId) :
    (accountIdValue a).toJson = encodeAccountId a := by
  simp [accountIdValue, encodeAccountId, Value.toJson]

private theorem listValue_toJson {α : Type} {f : α → Value} {g : α → Json}
    (h : ∀ a, (f a).toJson = g a) (l : List α) : (listValue f l).toJson = encodeList g l := by
  simp [listValue, encodeList, Value.toJson, h]

private theorem optionValue_toJson {α : Type} {f : α → Value} {g : α → Json}
    (h : ∀ a, (f a).toJson = g a) (o : Option α) : (optionValue f o).toJson = encodeOption g o := by
  cases o <;> simp [optionValue, encodeOption, Value.toJson, h]

private theorem stakePolicyValue_toJson (p : StakePolicy) :
    (stakePolicyValue p).toJson = encodeStakePolicy p := by
  cases p <;>
    simp [stakePolicyValue, encodeStakePolicy, Value.toJson, listValue_toJson natValue_toJson,
      digestValue_toJson]

private theorem selectionValue_toJson (s : Selection) :
    (selectionValue s).toJson = encodeSelection s := by
  cases s <;> simp [selectionValue, encodeSelection, Value.toJson, ratValue_toJson]

private theorem allocationValue_toJson (a : Allocation) :
    (allocationValue a).toJson = encodeAllocation a := by
  cases a <;> simp [allocationValue, encodeAllocation, Value.toJson, ratValue_toJson]

private theorem exclusionScopeValue_toJson (s : ExclusionScope) :
    (exclusionScopeValue s).toJson = encodeExclusionScope s := by
  cases s <;> simp [exclusionScopeValue, encodeExclusionScope, Value.toJson]

private theorem exclusionRuleValue_toJson (r : ExclusionRule) :
    (exclusionRuleValue r).toJson = encodeExclusionRule r := by
  simp [exclusionRuleValue, encodeExclusionRule, Value.toJson, exclusionScopeValue_toJson]

private theorem conditionValue_toJson (c : Condition) :
    (conditionValue c).toJson = encodeCondition c := by
  simp [conditionValue, encodeCondition, Value.toJson]

/-- A specification as a `JsonText.Value`: its thirteen fields in key order. -/
def specValue (s : StudySpec) : Value :=
  .obj
    [("allocation", optionValue allocationValue s.allocation),
     ("alpha", ratValue s.alpha),
     ("bound", ratValue s.bound),
     ("budgetAccount", optionValue accountIdValue s.budgetAccount),
     ("conditions", listValue conditionValue s.conditions),
     ("design", designValue s.design),
     ("exclusions", listValue exclusionRuleValue s.exclusions),
     ("margin", ratValue s.margin),
     ("maxAdmitted", natValue s.maxAdmitted),
     ("minAdmitted", natValue s.minAdmitted),
     ("scoreDigest", digestValue s.scoreDigest),
     ("selection", selectionValue s.selection),
     ("stakes", stakePolicyValue s.stakes)]

/-- The text value of a specification converts to its encoding. -/
theorem specValue_toJson (s : StudySpec) : (specValue s).toJson = encodeStudySpec s := by
  simp [specValue, encodeStudySpec, fields, Value.toJson, ratValue_toJson, natValue_toJson,
    digestValue_toJson, designValue_toJson, stakePolicyValue_toJson, selectionValue_toJson,
    optionValue_toJson allocationValue_toJson, optionValue_toJson accountIdValue_toJson,
    listValue_toJson exclusionRuleValue_toJson, listValue_toJson conditionValue_toJson]

/-- The `specification` column: the compact text of the specification, its
keys in order. -/
def specToText (s : StudySpec) : String := JsonText.render (specValue s)

/-- The specification read back from the column's text. -/
def specOfText? (t : String) : Except String StudySpec :=
  JsonText.parse t >>= fun v => decodeStudySpec v.toJson

/-- The text of a specification reads back as that specification. -/
theorem specOfText?_specToText (s : StudySpec) : specOfText? (specToText s) = .ok s := by
  unfold specOfText? specToText
  rw [JsonText.parse_render]
  show decodeStudySpec (specValue s).toJson = .ok s
  rw [specValue_toJson, decodeStudySpec_encodeStudySpec]

end Savi.Store.Json
