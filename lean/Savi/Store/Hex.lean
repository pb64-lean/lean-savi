import Savi.Core.Basic
import Pg.Types.Digits

/-!
# Bytes as hexadecimal text

Bytes rendered as lowercase hexadecimal, two digits per byte, and read back
from either case, with the round trip proved; and the digests of the runtime
in that form, which the `specification` column carries.
-/

namespace Savi.Store.Hex

/-- The lowercase hexadecimal digit of a value below 16. -/
def digit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- The value of a hexadecimal digit, lowercase or uppercase; `none` for any
other character. -/
def value? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- Two digits per byte, most significant first. -/
def encode : List UInt8 → List Char
  | [] => []
  | b :: rest => digit (b.toNat / 16) :: digit (b.toNat % 16) :: encode rest

/-- Bytes from an even number of hexadecimal digits; `none` otherwise. -/
def decode : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | c₁ :: c₂ :: rest =>
    match value? c₁, value? c₂, decode rest with
    | some h, some l, some t => some (UInt8.ofNat (h * 16 + l) :: t)
    | _, _, _ => none

/-- The digit of a value below 16 has that value. -/
theorem value?_digit {d : Nat} (h : d < 16) : value? (digit d) = some d := by
  unfold digit value?
  by_cases hd : d < 10
  · rw [ite_eq_left hd, Pg.toNat_ofNat_ascii (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  · rw [ite_eq_right hd, Pg.toNat_ofNat_ascii (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega

/-- The hexadecimal digits of bytes decode to those bytes. -/
theorem decode_encode (l : List UInt8) : decode (encode l) = some l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toNat < 256 := b.toNat_lt_size
    have hdiv : b.toNat / 16 < 16 := by omega
    have hmod : b.toNat % 16 < 16 := by omega
    simp only [encode, decode, value?_digit hdiv, value?_digit hmod, ih]
    have hval : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
    rw [hval, UInt8.ofNat_toNat]

end Savi.Store.Hex

namespace Savi

/-- The digest with the bytes of a digest is that digest. -/
theorem Digest.ofByteArray?_bytes (d : Digest) : Digest.ofByteArray? d.bytes = some d := by
  unfold Digest.ofByteArray?
  rw [dite_eq_left d.size]

/-- The digest as 64 lowercase hexadecimal digits. -/
def Digest.toHexString (d : Digest) : String :=
  String.ofList (Store.Hex.encode d.bytes.data.toList)

/-- The digest written as 64 hexadecimal digits, if the text is one. -/
def Digest.ofHexString? (s : String) : Option Digest :=
  (Store.Hex.decode s.toList).bind fun l => Digest.ofByteArray? ⟨⟨l⟩⟩

/-- The hexadecimal text of a digest parses back as that digest. -/
theorem Digest.ofHexString?_toHexString (d : Digest) :
    Digest.ofHexString? (Digest.toHexString d) = some d := by
  unfold Digest.ofHexString? Digest.toHexString
  rw [String.toList_ofList, Store.Hex.decode_encode, Option.bind_some]
  exact Digest.ofByteArray?_bytes d

end Savi
