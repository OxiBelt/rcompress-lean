import RCompress.Formats.Brotli.Reference.ExactLength

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

/-- Candidate set for a fixed word length. The distance field can
    use any admitted index, including aliases and cache symbols. -/
def Spelling (s : Standard) (large : Bool) (file : Shared.File) (n id : Nat)
    (out word : Bytes) :=
  SourceHit s large file n id out ∧ 0 < out.length ∧
  ∃ c : Choice, c.Valid (address file id) ∧ word = c.write n out.length

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat}
    {out word : Bytes}

theorem validWord (ok : Spelling s large file n id out word) :
    Shared.Represents s large file.put word out := by
  obtain ⟨hit,lo,c,h,rfl⟩ := ok
  exact ⟨_,Shared.File.read_iff.mp (Shared.File.roundtrip hit.valid),spec hit h lo⟩

theorem lengthsExact (hit : SourceHit s large file n id out) :
    (encode file n id out.length).length = bytePrice n (address file id) :=
  price _ hit.low hit.high (safe hit).2.2.2

theorem optimalAt (hit : SourceHit s large file n id out) (lo : 0 < out.length) :
    Spelling s large file n id out (encode file n id out.length) ∧
    ∀ j, id ≤ j → ∀ other, Spelling s large file n j out other →
      (encode file n id out.length).length ≤ other.length := by
  refine ⟨⟨hit,lo,_,(covered hit).1,rfl⟩,?_⟩
  rintro j le other ⟨hit2,_,c,h,rfl⟩
  have up := (safe hit2).2.2.1
  have sizes := (language n (safe hit).1 (show address file id ≤ address file j by
    unfold address;omega) up).2
  have best := shortest up h
  rw [lengthsExact hit,price _ hit.low hit.high (safe hit).2.2.2]
  unfold bytePrice bits at sizes ⊢
  omega

theorem witnessCosts :
    bytePrice 31 ordinaryMax = 13 ∧ bytePrice 31 addressMax = 19 ∧ bytePrice 4 1 = 9 := by
  decide +kernel

end RCompress.Brotli.Singleton
