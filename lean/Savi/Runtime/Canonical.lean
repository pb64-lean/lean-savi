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

/-- An encoder no encoding of which is a proper prefix of another. -/
def PrefixFree {α : Type} (f : α → ByteArray) : Prop :=
  ∀ ⦃a b : α⦄ ⦃r₁ r₂ : ByteArray⦄, f a ++ r₁ = f b ++ r₂ → a = b ∧ r₁ = r₂

/-- A prefix-free encoder cancels from the front of a concatenation. -/
theorem PrefixFree.eq_iff {α : Type} {f : α → ByteArray} (hf : PrefixFree f) {a b : α}
    {r₁ r₂ : ByteArray} : f a ++ r₁ = f b ++ r₂ ↔ a = b ∧ r₁ = r₂ :=
  ⟨fun h => hf h, fun ⟨ha, hr⟩ => by rw [ha, hr]⟩

/-- A prefix-free encoder is injective. -/
theorem PrefixFree.injective {α : Type} {f : α → ByteArray} (hf : PrefixFree f) :
    Function.Injective f := fun a b h =>
  (hf (r₁ := ByteArray.empty) (r₂ := ByteArray.empty) (by rw [h])).1

/-- A prefix-free encoder after an injective map is prefix-free. -/
theorem PrefixFree.comp {α β : Type} {f : β → ByteArray} (hf : PrefixFree f) {g : α → β}
    (hg : Function.Injective g) : PrefixFree fun a => f (g a) := fun _ _ _ _ h =>
  ⟨hg (hf h).1, (hf h).2⟩

private theorem append_cons_inj {α : Type} {x : α} {t₁ t₂ : List α} :
    ∀ {l₁ l₂ : List α}, x ∉ l₁ → x ∉ l₂ → l₁ ++ x :: t₁ = l₂ ++ x :: t₂ → l₁ = l₂ ∧ t₁ = t₂
  | [], [], _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: l₂, _, h₂, h => by simp_all
  | a :: l₁, [], h₁, _, h => by simp_all
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.mem_cons, not_or] at h₁ h₂
    obtain ⟨rfl, hl⟩ := append_cons_inj h₁.2 h₂.2 h.2
    exact ⟨by rw [h.1], hl⟩

private theorem natText_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h' := congrArg String.toList h
  rw [Nat.toString_eq_repr, Nat.toString_eq_repr, Nat.toList_repr, Nat.toList_repr] at h'
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), h', Nat.ofDigitChars_ten_toDigits]

private theorem natText_digits {n : Nat} {c : Char} (h : c ∈ (toString n).toList) :
    c.isDigit = true := by
  rw [Nat.toString_eq_repr, Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

private theorem negText (m : Nat) :
    (toString (Int.negSucc m)).toList = '-' :: (toString m.succ).toList := by
  show ("-" ++ m.succ.repr).toList = _
  rw [String.toList_append]; rfl

private theorem intText_inj : ∀ {a b : Int}, toString a = toString b → a = b
  | .ofNat _, .ofNat _, h => congrArg Int.ofNat (natText_inj h)
  | .ofNat m, .negSucc n, h =>
    absurd (natText_digits (n := m) (c := '-') (by
      show '-' ∈ (toString (Int.ofNat m)).toList
      rw [h, negText]; exact List.mem_cons_self)) (by decide)
  | .negSucc m, .ofNat n, h =>
    absurd (natText_digits (n := n) (c := '-') (by
      show '-' ∈ (toString (Int.ofNat n)).toList
      rw [← h, negText]; exact List.mem_cons_self)) (by decide)
  | .negSucc m, .negSucc n, h => by
    have h' := congrArg String.toList h
    rw [negText, negText] at h'
    rw [Nat.succ_inj.mp (natText_inj (String.toList_inj.mp (List.cons.inj h').2))]

private theorem slash_notMem_intText : ∀ i : Int, '/' ∉ (toString i).toList
  | .ofNat _ => fun h => absurd (natText_digits h) (by decide)
  | .negSucc m => fun h => by
    rw [negText] at h
    exact (List.mem_cons.mp h).elim (by decide) fun h => absurd (natText_digits h) (by decide)

private theorem ratText_inj {q r : Rat}
    (h : toString q.num ++ "/" ++ toString q.den = toString r.num ++ "/" ++ toString r.den) :
    q = r := by
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have e : "/".toList = ['/'] := rfl
  rw [e, List.append_assoc, List.append_assoc] at h'
  obtain ⟨hn, hd⟩ := append_cons_inj (slash_notMem_intText _) (slash_notMem_intText _) h'
  exact Rat.ext (intText_inj (String.toList_inj.mp hn)) (natText_inj (String.toList_inj.mp hd))

private theorem colon_notMem_natText (n : Nat) :
    (58 : UInt8) ∉ (toString n).toUTF8.data.toList := by
  rw [Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray, String.toByteArray_ofList,
    List.utf8Encode, List.data_toByteArray]
  intro h
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp h
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  have h1 : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (Nat.le_trans hd.2 (by decide))
  rw [String.utf8EncodeChar_eq_singleton h1, List.mem_singleton] at hb
  have h57 : c.val.toNat ≤ 57 := hd.2
  have : c.val.toUInt8.toNat = 58 := by rw [← hb]; rfl
  rw [UInt32.toNat_toUInt8] at this
  omega

/-- `bytes` is prefix-free. -/
theorem bytes_prefixFree : PrefixFree bytes := by
  intro a b r₁ r₂ h
  have h' := congrArg (·.data.toList) h
  simp only [bytes, ByteArray.data_append, Array.toList_append, List.append_assoc] at h'
  have e : ":".toUTF8.data.toList = [58] := rfl
  rw [e, List.singleton_append, List.singleton_append] at h'
  obtain ⟨hn, ht⟩ := append_cons_inj (colon_notMem_natText _) (colon_notMem_natText _) h'
  have hs : a.size = b.size :=
    natText_inj (String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp hn)))
  obtain ⟨ha, hr⟩ := List.append_inj ht (by simpa using hs)
  exact ⟨ByteArray.ext (Array.toList_inj.mp ha), ByteArray.ext (Array.toList_inj.mp hr)⟩

/-- `string` is prefix-free. -/
theorem string_prefixFree : PrefixFree string :=
  bytes_prefixFree.comp fun _ _ h => String.toByteArray_inj.mp h

/-- `nat` is prefix-free. -/
theorem nat_prefixFree : PrefixFree nat := string_prefixFree.comp fun _ _ => natText_inj

/-- `int` is prefix-free. -/
theorem int_prefixFree : PrefixFree int := string_prefixFree.comp fun _ _ => intText_inj

/-- `rat` is prefix-free. -/
theorem rat_prefixFree : PrefixFree rat := string_prefixFree.comp fun _ _ => ratText_inj

/-- `bool` is prefix-free. -/
theorem bool_prefixFree : PrefixFree bool :=
  string_prefixFree.comp fun a b h => by cases a <;> cases b <;> simp_all

/-- `digest` is prefix-free. -/
theorem digest_prefixFree : PrefixFree digest :=
  bytes_prefixFree.comp fun a b h => by cases a; cases b; simp_all

private theorem foldl_append (l : List ByteArray) (acc : ByteArray) :
    l.foldl (· ++ ·) acc = acc ++ l.foldl (· ++ ·) ByteArray.empty := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (_ ++ x)]
    simp [ByteArray.append_assoc]

private theorem concat_inj {α : Type} {f : α → ByteArray} (hf : PrefixFree f) {r₁ r₂ : ByteArray} :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (l₁.map f).foldl (· ++ ·) ByteArray.empty ++ r₁ =
        (l₂.map f).foldl (· ++ ·) ByteArray.empty ++ r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, h => ⟨rfl, by simpa using h⟩
  | a :: l₁, b :: l₂, hl, h => by
    simp only [List.map_cons, List.foldl_cons, ByteArray.empty_append] at h
    rw [foldl_append, foldl_append _ (f b), ByteArray.append_assoc, ByteArray.append_assoc] at h
    obtain ⟨rfl, ht⟩ := hf h
    obtain ⟨rfl, hr⟩ := concat_inj hf (Nat.succ_inj.mp hl) ht
    exact ⟨rfl, hr⟩

/-- `list f` is prefix-free when `f` is. -/
theorem list_prefixFree {α : Type} {f : α → ByteArray} (hf : PrefixFree f) :
    PrefixFree (list f) := fun l₁ l₂ _ _ h => by
  rw [list, list, ByteArray.append_assoc, ByteArray.append_assoc] at h
  obtain ⟨hl, h⟩ := nat_prefixFree h
  exact concat_inj hf hl h

/-- `option f` is prefix-free when `f` is. -/
theorem option_prefixFree {α : Type} {f : α → ByteArray} (hf : PrefixFree f) :
    PrefixFree (option f) := fun a b _ _ h => by
  cases a <;> cases b <;>
    simp_all [option, ByteArray.append_assoc, string_prefixFree.eq_iff, hf.eq_iff]

/-- `arm` is prefix-free. -/
theorem arm_prefixFree : PrefixFree arm := fun a b _ _ h => by
  cases a <;> cases b <;> simp_all [arm, string_prefixFree.eq_iff]

/-- `design` is prefix-free. -/
theorem design_prefixFree : PrefixFree design := fun a b _ _ h => by
  cases a <;> cases b <;> simp_all [design, string_prefixFree.eq_iff]

/-- `input` is prefix-free. -/
theorem input_prefixFree : PrefixFree input := fun a b _ _ h => by
  cases a <;> cases b <;>
    simp_all [input, ByteArray.append_assoc, string_prefixFree.eq_iff, rat_prefixFree.eq_iff,
      arm_prefixFree.eq_iff]

/-- `inputs` is injective. -/
theorem inputs_injective : Function.Injective inputs := (list_prefixFree input_prefixFree).injective

/-- `verdict` is prefix-free. -/
theorem verdict_prefixFree : PrefixFree verdict := fun a b _ _ h => by
  cases a; cases b
  simpa [verdict, ByteArray.append_assoc, string_prefixFree.eq_iff, bool_prefixFree.eq_iff,
    digest_prefixFree.eq_iff, and_assoc] using h

/-- `selection` is prefix-free. -/
theorem selection_prefixFree : PrefixFree selection := fun a b _ _ h => by
  cases a <;> cases b <;>
    simp_all [selection, ByteArray.append_assoc, string_prefixFree.eq_iff, rat_prefixFree.eq_iff]

/-- `allocation` is prefix-free. -/
theorem allocation_prefixFree : PrefixFree allocation := fun a b _ _ h => by
  cases a <;> cases b <;>
    simp_all [allocation, ByteArray.append_assoc, string_prefixFree.eq_iff, rat_prefixFree.eq_iff]

/-- `exclusionScope` is prefix-free. -/
theorem exclusionScope_prefixFree : PrefixFree exclusionScope := fun a b _ _ h => by
  cases a <;> cases b <;> simp_all [exclusionScope, string_prefixFree.eq_iff]

/-- `exclusionRule` is prefix-free. -/
theorem exclusionRule_prefixFree : PrefixFree exclusionRule := fun a b _ _ h => by
  cases a; cases b
  simpa [exclusionRule, ByteArray.append_assoc, string_prefixFree.eq_iff,
    exclusionScope_prefixFree.eq_iff, and_assoc] using h

/-- `condition` is prefix-free. -/
theorem condition_prefixFree : PrefixFree condition := fun a b _ _ h => by
  cases a; cases b
  simpa [condition, ByteArray.append_assoc, string_prefixFree.eq_iff, and_assoc] using h

/-- `stakePolicy` is prefix-free. -/
theorem stakePolicy_prefixFree : PrefixFree stakePolicy := fun a b _ _ h => by
  cases a <;> cases b <;>
    simp_all [stakePolicy, ByteArray.append_assoc, string_prefixFree.eq_iff,
      (list_prefixFree nat_prefixFree).eq_iff, digest_prefixFree.eq_iff]

/-- `accountId` is prefix-free. -/
theorem accountId_prefixFree : PrefixFree accountId :=
  string_prefixFree.comp fun a b h => by cases a; cases b; simp_all

/-- `studySpec` is prefix-free. -/
theorem studySpec_prefixFree : PrefixFree studySpec := fun a b _ _ h => by
  cases a; cases b
  simpa [studySpec, ByteArray.append_assoc, design_prefixFree.eq_iff, rat_prefixFree.eq_iff,
    nat_prefixFree.eq_iff, stakePolicy_prefixFree.eq_iff, selection_prefixFree.eq_iff,
    (option_prefixFree allocation_prefixFree).eq_iff,
    (list_prefixFree exclusionRule_prefixFree).eq_iff,
    (list_prefixFree condition_prefixFree).eq_iff, digest_prefixFree.eq_iff,
    (option_prefixFree accountId_prefixFree).eq_iff, and_assoc] using h

/-- `studySpec` is injective. -/
theorem studySpec_injective : Function.Injective studySpec := studySpec_prefixFree.injective

end Savi.Canonical
