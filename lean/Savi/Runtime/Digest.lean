import Savi.Core.Basic
import Savi.Spec.Study
import Savi.Runtime.Canonical
import Pg.Crypto.Sha256
import Pg.Crypto.Hex

/-!
# Digests

The digest primitive, SHA-256 over the canonical encoding, and the digests
the runtime stores: of an accepted prefix, of a study specification, and of
the library build.
-/

namespace Savi

/-- SHA-256 yields 32 bytes. -/
theorem sha256_size (b : ByteArray) : (Pg.Crypto.sha256 b).size = 32 := by
  unfold Pg.Crypto.sha256
  simp only [Id.run, bind, pure]
  split
  simp only [List.forIn_cons, List.forIn_nil, bind, pure, ByteArray.size_push, ByteArray.size_empty]

/-- The SHA-256 digest of a byte string. -/
def Digest.ofBytes (b : ByteArray) : Digest := ⟨Pg.Crypto.sha256 b, sha256_size b⟩

/-- The digest as 64 lowercase hexadecimal digits. -/
def Digest.toHex (d : Digest) : String := Pg.Crypto.toHexLower d.bytes

/-- The digest written as 64 hexadecimal digits, if the text is one. -/
def Digest.ofHex? (s : String) : Option Digest := (Pg.Crypto.ofHex? s).bind Digest.ofByteArray?

/-- The digest of an accepted prefix: SHA-256 of the canonical encoding of
its per-unit inputs. -/
def digest (pre : List Input) : Digest := Digest.ofBytes (Canonical.inputs pre)

/-- The digest of a study specification: SHA-256 of its canonical
encoding. -/
def specificationDigest (s : StudySpec) : Digest := Digest.ofBytes (Canonical.studySpec s)

/-- The identity of the library build: its module name and version. -/
def runtimeVersion : String := "lean-savi 0.1.0"

/-- The digest of the library build: SHA-256 of the canonical encoding of
`runtimeVersion`. -/
def runtimeDigest : Digest := Digest.ofBytes (Canonical.string runtimeVersion)

end Savi
