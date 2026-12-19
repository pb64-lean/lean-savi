import Lean.Data.Json
import Savi.Store.Decimal

/-!
# JSON text

A JSON value with integer numbers and objects as lists of members, its
compact text, and a total parser of JSON text. The parser accepts whitespace
between tokens and every string escape of RFC 8259, keeps the members of an
object in their textual order, and refuses numbers with a fraction or an
exponent. It reads the text of every value back to that value.
-/

namespace Savi.Store.JsonText

/-- A JSON value: its numbers are integers and its objects list their
members in order. -/
inductive Value where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (elems : List Value)
  | obj (fields : List (String × Value))

/-- The value as a `Lean.Json`: a number without an exponent, an object
built from its members in order, a later member replacing an earlier one of
the same key. -/
def Value.toJson : Value → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num ⟨n, 0⟩
  | .str s => .str s
  | .arr elems => .arr (elems.map Value.toJson).toArray
  | .obj fields => Lean.Json.mkObj (fields.map fun p => (p.1, p.2.toJson))
decreasing_by
  · have := List.sizeOf_lt_of_mem ‹_ ∈ _›
    simp_wf
    omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ _›
    have : sizeOf p.2 < sizeOf p := by
      rcases p with ⟨k, v⟩
      simp
      omega
    simp_wf
    omega

/-! ### Printing -/

/-- The lowercase hexadecimal digit of a number below sixteen. -/
private def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- A character of a string as written between the quotes: `\"`, `\\`, `\n`,
`\r`, `\u00XX` below U+0020, and itself otherwise. -/
private def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c.toNat < 32 then
    ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- The characters of a string, each escaped. -/
private def escape : List Char → List Char
  | [] => []
  | c :: rest => escapeChar c ++ escape rest

/-- A string as JSON text: its escaped characters between quotes. -/
private def strChars (s : String) : List Char := '"' :: (escape s.toList ++ ['"'])

mutual

/-- The compact text of a value. -/
private def Value.chars : Value → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => Decimal.int n
  | .str s => strChars s
  | .arr [] => ['[', ']']
  | .arr (v :: vs) => '[' :: (v.chars ++ tailChars vs)
  | .obj [] => ['{', '}']
  | .obj ((k, v) :: fs) => '{' :: (strChars k ++ ':' :: (v.chars ++ fieldsTailChars fs))

/-- The text after the first element of an array: each further element after
a comma, then the closing bracket. -/
private def tailChars : List Value → List Char
  | [] => [']']
  | v :: vs => ',' :: (v.chars ++ tailChars vs)

/-- The text after the first member of an object: each further member after
a comma, then the closing brace. -/
private def fieldsTailChars : List (String × Value) → List Char
  | [] => ['}']
  | (k, v) :: fs => ',' :: (strChars k ++ ':' :: (v.chars ++ fieldsTailChars fs))

end

/-- The compact text of a value: no whitespace, the members of an object in
their order, and strings escaped as `Lean.Json.compress` escapes them. -/
def render (v : Value) : String := String.ofList v.chars

/-! ### Parsing -/

/-- The text after leading whitespace. -/
private def skipWs (cs : List Char) : List Char := cs.dropWhile Pg.isAsciiSpace

/-- Whether a character belongs to an integer: the sign or a digit. -/
private def isNumChar (c : Char) : Bool := c == '-' || Pg.isAsciiDigit c

/-- An integer in canonical decimal form, or `-0`, and the text after it.
The integer extends over every following sign and digit, so a leading zero
or a second sign is refused. -/
private def number (cs : List Char) : Except String (Value × List Char) :=
  let token := cs.takeWhile isNumChar
  match Decimal.int? token with
  | some n =>
    if token = Decimal.int n ∨ token = ['-', '0'] then .ok (.num n, cs.dropWhile isNumChar)
    else .error "a JSON number cannot have a leading zero"
  | none => .error "malformed JSON number"

/-- The value of a hexadecimal digit of either case. -/
private def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- The value of four hexadecimal digits. -/
private def hex4 (a b c d : Char) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some a, some b, some c, some d => some (((a * 16 + b) * 16 + c) * 16 + d)
  | _, _, _, _ => none

/-- The character a one-letter escape stands for. -/
private def simpleEscape (e : Char) : Option Char :=
  if e = '"' then some '"'
  else if e = '\\' then some '\\'
  else if e = '/' then some '/'
  else if e = 'b' then some '\x08'
  else if e = 'f' then some '\x0c'
  else if e = 'n' then some '\n'
  else if e = 'r' then some '\r'
  else if e = 't' then some '\t'
  else none

/-- A character put in front of the characters read after it. -/
private def push (c : Char) (r : Except String (List Char × List Char)) :
    Except String (List Char × List Char) :=
  r.map fun p => (c :: p.1, p.2)

/-- The characters of a string up to its closing quote, unescaped, and the
text after the quote. A `\u` escape of a high surrogate must be followed by
one of a low surrogate, and the two stand for one character; an unpaired
surrogate and an unescaped character below U+0020 are refused. -/
private def stringBody : List Char → Except String (List Char × List Char)
  | [] => .error "unterminated JSON string"
  | c :: rest =>
    if c = '"' then .ok ([], rest)
    else if c = '\\' then
      match rest with
      | [] => .error "unterminated JSON string"
      | e :: rest =>
        if e = 'u' then
          match rest with
          | a :: b :: c :: d :: rest =>
            match hex4 a b c d with
            | none => .error "malformed \\u escape in a JSON string"
            | some hi =>
              if 0xD800 ≤ hi ∧ hi < 0xDC00 then
                match rest with
                | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
                  match hex4 a b c d with
                  | none => .error "malformed \\u escape in a JSON string"
                  | some lo =>
                    if 0xDC00 ≤ lo ∧ lo < 0xE000 then
                      push (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)))
                        (stringBody rest)
                    else .error "unpaired surrogate in a JSON string"
                | _ => .error "unpaired surrogate in a JSON string"
              else if 0xDC00 ≤ hi ∧ hi < 0xE000 then .error "unpaired surrogate in a JSON string"
              else push (Char.ofNat hi) (stringBody rest)
          | _ => .error "malformed \\u escape in a JSON string"
        else
          match simpleEscape e with
          | some c => push c (stringBody rest)
          | none => .error "unknown escape in a JSON string"
    else if c.toNat < 32 then .error "unescaped control character in a JSON string"
    else push c (stringBody rest)

/-- The key of a member and the text after its colon. -/
private def key (cs : List Char) : Except String (String × List Char) :=
  match skipWs cs with
  | [] => .error "unexpected end of JSON text"
  | c :: rest =>
    if c = '"' then
      match stringBody rest with
      | .error e => .error e
      | .ok (k, rest) =>
        match skipWs rest with
        | [] => .error "unexpected end of JSON text"
        | c :: rest =>
          if c = ':' then .ok (String.ofList k, rest)
          else .error "a colon was expected after a JSON object key"
    else .error "a JSON object key was expected"

/-- `null`, `true` or `false`, and the text after it. -/
private def literal : List Char → Except String (Value × List Char)
  | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.null, rest)
  | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.bool true, rest)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.bool false, rest)
  | _ => .error "a JSON value was expected"

mutual

/-- A value after optional whitespace, and the text after it. The first
argument bounds the calls still allowed; the length of the text suffices. -/
private def value : Nat → List Char → Except String (Value × List Char)
  | 0, _ => .error "unexpected end of JSON text"
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => .error "unexpected end of JSON text"
    | c :: rest =>
      if isNumChar c then number (c :: rest)
      else if c = '"' then (stringBody rest).map fun p => (.str (String.ofList p.1), p.2)
      else if c = '[' then
        match skipWs rest with
        | [] => .error "unexpected end of JSON text"
        | d :: rest =>
          if d = ']' then .ok (.arr [], rest)
          else do
            let (v, rest) ← value fuel (d :: rest)
            let (vs, rest) ← tail fuel rest
            pure (.arr (v :: vs), rest)
      else if c = '{' then
        match skipWs rest with
        | [] => .error "unexpected end of JSON text"
        | d :: rest =>
          if d = '}' then .ok (.obj [], rest)
          else do
            let (k, rest) ← key (d :: rest)
            let (v, rest) ← value fuel rest
            let (fs, rest) ← fieldsTail fuel rest
            pure (.obj ((k, v) :: fs), rest)
      else literal (c :: rest)

/-- The elements of an array after its first, through the closing bracket,
and the text after it. -/
private def tail : Nat → List Char → Except String (List Value × List Char)
  | 0, _ => .error "unexpected end of JSON text"
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => .error "unexpected end of JSON text"
    | c :: rest =>
      if c = ']' then .ok ([], rest)
      else if c = ',' then do
        let (v, rest) ← value fuel rest
        let (vs, rest) ← tail fuel rest
        pure (v :: vs, rest)
      else .error "a comma or a closing bracket was expected in a JSON array"

/-- The members of an object after its first, through the closing brace, and
the text after it. -/
private def fieldsTail : Nat → List Char → Except String (List (String × Value) × List Char)
  | 0, _ => .error "unexpected end of JSON text"
  | fuel + 1, cs =>
    match skipWs cs with
    | [] => .error "unexpected end of JSON text"
    | c :: rest =>
      if c = '}' then .ok ([], rest)
      else if c = ',' then do
        let (k, rest) ← key rest
        let (v, rest) ← value fuel rest
        let (fs, rest) ← fieldsTail fuel rest
        pure ((k, v) :: fs, rest)
      else .error "a comma or a closing brace was expected in a JSON object"

end

/-- The value a JSON text denotes. Whitespace may surround every token, the
members of an object come in their textual order, and a number is an integer:
a fraction or an exponent is refused, as is anything after the value. -/
def parse (s : String) : Except String Value :=
  match value s.toList.length s.toList with
  | .error e => .error e
  | .ok (v, rest) =>
    match skipWs rest with
    | [] => .ok v
    | _ :: _ => .error "unexpected text after the JSON value"

/-! ### The round trip -/

/-- Characters a predicate tells apart differ. -/
private theorem ne_of_pred {p : Char → Bool} {c d : Char} (hc : p c = true) (hd : p d = false) :
    c ≠ d :=
  fun h => by rw [h, hd] at hc; cases hc

private theorem skipWs_cons {c : Char} (h : Pg.isAsciiSpace c = false) (rest : List Char) :
    skipWs (c :: rest) = c :: rest := by
  simp [skipWs, h]

/-- The text after a value does not continue an integer. -/
private def Follow (rest : List Char) : Prop := ∀ c t, rest = c :: t → isNumChar c = false

private theorem follow_cons {c : Char} (h : isNumChar c = false) (t : List Char) :
    Follow (c :: t) :=
  fun _ _ heq => by cases heq; exact h

private theorem isAsciiSpace_of_isNumChar {c : Char} (h : isNumChar c = true) :
    Pg.isAsciiSpace c = false := by
  simp [Pg.isAsciiSpace, ne_of_pred h (d := ' ') rfl, ne_of_pred h (d := '\t') rfl,
    ne_of_pred h (d := '\n') rfl, ne_of_pred h (d := '\r') rfl]

private theorem isNumChar_of_mem_int (n : Int) : ∀ c ∈ Decimal.int n, isNumChar c = true := by
  intro c hc
  have hdigit : c ∈ Pg.natDigits n.natAbs → isNumChar c = true := fun h => by
    simp [isNumChar, Pg.isAsciiDigit_of_mem_natDigits _ _ h]
  unfold Decimal.int at hc
  split at hc
  · rcases List.mem_cons.mp hc with rfl | h
    · rfl
    · exact hdigit h
  · exact hdigit hc

private theorem int_eq_cons (n : Int) : ∃ c t, Decimal.int n = c :: t ∧ isNumChar c = true := by
  cases h : Decimal.int n with
  | nil =>
    unfold Decimal.int at h
    split at h
    · cases h
    · exact absurd h (Pg.natDigits_ne_nil _)
  | cons c t => exact ⟨c, t, rfl, isNumChar_of_mem_int n c (h ▸ List.mem_cons_self)⟩

private theorem span_append {p : Char → Bool} : ∀ (l : List Char) {rest : List Char},
    (∀ c ∈ l, p c = true) → (∀ c t, rest = c :: t → p c = false) →
    (l ++ rest).takeWhile p = l ∧ (l ++ rest).dropWhile p = rest
  | [], rest, _, hrest => by
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons c t => simp [hrest c t rfl]
  | a :: l, rest, hl, hrest => by
    have ih := span_append l (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hrest
    simp [hl a List.mem_cons_self, ih.1, ih.2]

private theorem number_int (n : Int) {rest : List Char} (hrest : Follow rest) :
    number (Decimal.int n ++ rest) = .ok (.num n, rest) := by
  obtain ⟨htake, hdrop⟩ := span_append (Decimal.int n) (isNumChar_of_mem_int n) hrest
  simp only [number, htake, hdrop, Decimal.int?_int, true_or, ite_true]

private theorem hexVal_hexDigit : ∀ d, d < 16 → hexVal (hexDigit d) = some d := by decide

private theorem stringBody_escapeChar (c : Char) (rest : List Char) :
    stringBody (escapeChar c ++ rest) = push c (stringBody rest) := by
  unfold escapeChar
  by_cases h1 : c = '"'
  · subst h1; rw [stringBody.eq_def]; simp [simpleEscape]
  by_cases h2 : c = '\\'
  · subst h2; rw [stringBody.eq_def]; simp [simpleEscape]
  by_cases h3 : c = '\n'
  · subst h3; rw [stringBody.eq_def]; simp [simpleEscape]
  by_cases h4 : c = '\r'
  · subst h4; rw [stringBody.eq_def]; simp [simpleEscape]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  by_cases h5 : c.toNat < 32
  · have hhex : hex4 '0' '0' (hexDigit (c.toNat / 16)) (hexDigit (c.toNat % 16)) = some c.toNat := by
      have h0 : hexVal '0' = some 0 := rfl
      simp only [hex4, h0, hexVal_hexDigit _ (show c.toNat / 16 < 16 by omega),
        hexVal_hexDigit _ (Nat.mod_lt _ (by decide : 0 < 16))]
      congr 1
      omega
    have hhigh : ¬(0xD800 ≤ c.toNat ∧ c.toNat < 0xDC00) := by omega
    have hlow : ¬(0xDC00 ≤ c.toNat ∧ c.toNat < 0xE000) := by omega
    rw [ite_eq_left h5, stringBody.eq_def]
    simp [hhex, hhigh, hlow, Char.ofNat_toNat]
  · rw [ite_eq_right h5, stringBody.eq_def]
    simp [h1, h2, h5]

private theorem stringBody_escape (l rest : List Char) :
    stringBody (escape l ++ '"' :: rest) = .ok (l, rest) := by
  induction l with
  | nil => rw [stringBody.eq_def]; rfl
  | cons c l ih => rw [escape, List.append_assoc, stringBody_escapeChar, ih]; rfl

private theorem key_strChars (k : String) (rest : List Char) :
    key (strChars k ++ ':' :: rest) = .ok (k, rest) := by
  have h : strChars k ++ ':' :: rest = '"' :: (escape k.toList ++ '"' :: ':' :: rest) := by
    simp [strChars]
  rw [h, key, skipWs_cons (by decide)]
  simp only [ite_true, stringBody_escape, skipWs_cons (show Pg.isAsciiSpace ':' = false by decide),
    String.ofList_toList]

private theorem chars_eq_cons (v : Value) :
    ∃ c t, v.chars = c :: t ∧ Pg.isAsciiSpace c = false ∧ c ≠ ']' := by
  cases v with
  | null => exact ⟨'n', _, by rw [Value.chars], by decide, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, by rw [Value.chars], by decide, by decide⟩
  | num n =>
    obtain ⟨c, t, h, hc⟩ := int_eq_cons n
    exact ⟨c, t, by rw [Value.chars, h], isAsciiSpace_of_isNumChar hc, ne_of_pred hc rfl⟩
  | str s => exact ⟨'"', _, by rw [Value.chars, strChars], by decide, by decide⟩
  | arr es => cases es <;> exact ⟨'[', _, by rw [Value.chars], by decide, by decide⟩
  | obj fs =>
    rcases fs with _ | ⟨⟨k, v⟩, fs⟩ <;> exact ⟨'{', _, by rw [Value.chars], by decide, by decide⟩

private theorem tailChars_follow (vs : List Value) (rest : List Char) :
    Follow (tailChars vs ++ rest) := by
  cases vs <;> exact follow_cons rfl _

private theorem fieldsTailChars_follow (fs : List (String × Value)) (rest : List Char) :
    Follow (fieldsTailChars fs ++ rest) := by
  rcases fs with _ | ⟨⟨k, v⟩, fs⟩ <;> exact follow_cons rfl _

private theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a :=
  rfl

private theorem map_ok {α β : Type} (f : α → β) (a : α) :
    f <$> (Except.ok a : Except String α) = .ok (f a) :=
  rfl

/-- With calls allowed up to the length of the text, the parser reads the
text of a value, of the rest of an array and of the rest of an object back,
and leaves what follows it. -/
private theorem value_chars : ∀ fuel : Nat,
    (∀ (v : Value) (rest : List Char), v.chars.length ≤ fuel → Follow rest →
      value fuel (v.chars ++ rest) = .ok (v, rest)) ∧
    (∀ (vs : List Value) (rest : List Char), (tailChars vs).length ≤ fuel →
      tail fuel (tailChars vs ++ rest) = .ok (vs, rest)) ∧
    (∀ (fs : List (String × Value)) (rest : List Char), (fieldsTailChars fs).length ≤ fuel →
      fieldsTail fuel (fieldsTailChars fs ++ rest) = .ok (fs, rest)) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun v rest h _ => ?_, fun vs rest h => ?_, fun fs rest h => ?_⟩
    · obtain ⟨c, t, hc, _⟩ := chars_eq_cons v
      rw [hc] at h
      simp at h
    · cases vs <;> simp [tailChars] at h
    · rcases fs with _ | ⟨⟨k, v⟩, fs⟩ <;> simp [fieldsTailChars] at h
  | succ fuel ih =>
    obtain ⟨ihv, iht, ihf⟩ := ih
    refine ⟨fun v rest h hrest => ?_, fun vs rest h => ?_, fun fs rest h => ?_⟩
    · cases v with
      | null => rfl
      | bool b => cases b <;> rfl
      | num n =>
        obtain ⟨c, t, hc, hnum⟩ := int_eq_cons n
        have hn := number_int n hrest
        rw [Value.chars]
        rw [hc, List.cons_append] at hn ⊢
        rw [value, skipWs_cons (isAsciiSpace_of_isNumChar hnum)]
        simp only [hnum, ite_true]
        exact hn
      | str s =>
        have hs : (Value.str s).chars ++ rest = '"' :: (escape s.toList ++ '"' :: rest) := by
          simp [Value.chars, strChars]
        rw [hs, value, skipWs_cons (by decide)]
        simp [isNumChar, Pg.isAsciiDigit, stringBody_escape, Except.map, String.ofList_toList]
      | arr es =>
        cases es with
        | nil => rfl
        | cons v vs =>
          simp only [Value.chars, List.length_cons, List.length_append] at h
          obtain ⟨c, t, hc, hspace, hne⟩ := chars_eq_cons v
          have hv := ihv v (tailChars vs ++ rest) (by omega) (tailChars_follow vs rest)
          have ht := iht vs rest (by omega)
          have hs : (Value.arr (v :: vs)).chars ++ rest = '[' :: (c :: (t ++ (tailChars vs ++ rest))) := by
            simp [Value.chars, hc]
          rw [hc, List.cons_append] at hv
          rw [hs, value, skipWs_cons (by decide)]
          simp [isNumChar, Pg.isAsciiDigit, skipWs_cons hspace, hne, hv, ht, ok_bind, map_ok]
      | obj fs =>
        rcases fs with _ | ⟨⟨k, v⟩, fs⟩
        · rfl
        · simp only [Value.chars, List.length_cons, List.length_append] at h
          have hk := key_strChars k (v.chars ++ (fieldsTailChars fs ++ rest))
          have hv := ihv v (fieldsTailChars fs ++ rest) (by omega) (fieldsTailChars_follow fs rest)
          have hf := ihf fs rest (by omega)
          have hs : (Value.obj ((k, v) :: fs)).chars ++ rest =
              '{' :: (strChars k ++ ':' :: (v.chars ++ (fieldsTailChars fs ++ rest))) := by
            simp [Value.chars]
          have hq : strChars k ++ ':' :: (v.chars ++ (fieldsTailChars fs ++ rest)) =
              '"' :: (escape k.toList ++ '"' :: ':' :: (v.chars ++ (fieldsTailChars fs ++ rest))) := by
            simp [strChars]
          rw [hq] at hk
          rw [hs, hq, value, skipWs_cons (by decide)]
          simp [isNumChar, Pg.isAsciiDigit, skipWs_cons (show Pg.isAsciiSpace '"' = false by decide),
            hk, hv, hf, ok_bind, map_ok]
    · cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [tailChars, List.length_cons, List.length_append] at h
        have hv := ihv v (tailChars vs ++ rest) (by omega) (tailChars_follow vs rest)
        have ht := iht vs rest (by omega)
        have hs : tailChars (v :: vs) ++ rest = ',' :: (v.chars ++ (tailChars vs ++ rest)) := by
          simp [tailChars]
        rw [hs, tail, skipWs_cons (by decide)]
        simp [hv, ht, ok_bind, map_ok]
    · rcases fs with _ | ⟨⟨k, v⟩, fs⟩
      · rfl
      · simp only [fieldsTailChars, List.length_cons, List.length_append] at h
        have hk := key_strChars k (v.chars ++ (fieldsTailChars fs ++ rest))
        have hv := ihv v (fieldsTailChars fs ++ rest) (by omega) (fieldsTailChars_follow fs rest)
        have hf := ihf fs rest (by omega)
        have hs : fieldsTailChars ((k, v) :: fs) ++ rest =
            ',' :: (strChars k ++ ':' :: (v.chars ++ (fieldsTailChars fs ++ rest))) := by
          simp [fieldsTailChars]
        rw [hs, fieldsTail, skipWs_cons (by decide)]
        simp [hk, hv, hf, ok_bind, map_ok]

/-- The text of a value parses back to that value. -/
theorem parse_render (v : Value) : parse (render v) = .ok v := by
  have h := (value_chars v.chars.length).1 v [] (Nat.le_refl _) (fun _ _ h => nomatch h)
  rw [List.append_nil] at h
  simp only [parse, render, String.toList_ofList, h]
  rfl

end Savi.Store.JsonText
