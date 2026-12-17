import RCompress.Formats.Zlib.Preset.AgreementEdges

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- Digest covers the original dictionary. Reverse order makes the next
    compared position the head of the still unconsumed list. -/
structure Image where
  identifier : UInt32
  recent : Bytes
  deriving BEq, Repr

@[noinline] def freeze (d : Bytes) : Image :=
  ⟨UInt32.ofNat (Adler.checksum d),(retain 32768 d).reverse⟩

def Image.history (s : Image) (w : Nat) := (s.recent.take w).reverse

theorem identifier (d : Bytes) : (freeze d).identifier.toNat = Adler.digest d := by
  simp only [freeze,UInt32.toNat_ofNat',Adler.checksum_eq,
    Nat.mod_eq_of_lt (show Adler.digest d < 2^32 from Adler.digest_bound d)]

theorem history {w : Nat} (limit : w ≤ 32768) (d : Bytes) :
    (freeze d).history w = retain w d := by
  simp only [Image.history,freeze,List.take_reverse,List.reverse_reverse]
  exact Credit.shrink limit d

theorem charged (d : Bytes) : (freeze d).recent.length = min 32768 d.length := by
  rw [freeze,List.length_reverse,retain_length]

def pair (a b : Image) : Nat :=
  if a.identifier = b.identifier then tier (common 32768 a.recent b.recent) else 0

theorem sameId (d e : Bytes) :
    (freeze d).identifier = (freeze e).identifier ↔ Adler.digest d = Adler.digest e := by
  rw [←identifier d,←identifier e,UInt32.toNat_inj]

theorem paired (d e : Bytes) : pair (freeze d) (freeze e) = tag d e := by
  rw [pair,tag,encode]
  by_cases h : Adler.digest d = Adler.digest e
  · rw [ite_eq_left ((sameId ..).mpr h),ite_eq_left ((idEq ..).mpr h)]
    simp only [freeze,Preset.compare,inspectPair,shared]
  · rw [ite_eq_right (mt (sameId ..).mp h),ite_eq_right (mt (idEq ..).mp h)]

end Signature

end RCompress.Zlib.Preset
