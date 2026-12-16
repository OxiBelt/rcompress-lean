import RCompress.Formats.Deflate.Coupled.ShortCatalogue

namespace RCompress.Deflate.Coupled
open LZ Wire PrefixCode RCompress.Deflate.Dynamic RCompress.Deflate.Learned

def Best (x : UInt8) (k : Nat) :=
  (∃ b v, Single x b v k) ∧ ∀ b v m, Single x b v m → k ≤ m

namespace Catalogue

theorem widths (j : Id) :
    Carries (book j) (byte j) ∧ usedBits (book j) (byte j) = 2 := by
  have low : whereAt j < 256 := by rw [← index];exact UInt8.toNat_lt _
  have first : PrefixCode.width (vector j) (whereAt j) = 1 := by
    rw [PrefixCode.width,vector,vector_at (n := 257) low (by decide) (by omega),ite_eq_left (.inl rfl)]
    rfl
  have last : PrefixCode.width (vector j) 256 = 1 := by
    rw [PrefixCode.width,vector,vector_at (n := 257) low (by decide) (by decide),ite_eq_left (.inr rfl)]
    rfl
  change 0 < PrefixCode.width (vector j) (byte j).toNat ∧
    PrefixCode.width (vector j) (byte j).toNat + PrefixCode.width (vector j) 256 = 2
  rw [index,first,last];decide

theorem length (j : Id) : (book j).bitCount [.lit (byte j)] = 92 := by
  rw [charged,(widths j).2]
  have size : (book j).fields.length = 87 := by
    change (m.bits ++ Script.write m (program j)).length = _
    rw [List.length_append,meta_size,Script.priced,(checked j).2]
    rfl
  rw [size]

end Catalogue

theorem all92 (x : UInt8) : Best x 92 ↔ shortIndex x.toNat := by
  constructor
  · rintro ⟨⟨b,v,wire⟩,_⟩
    have h := unique wire
    exact must h.1 h.2.1.symm
  · intro ok
    obtain ⟨j,rfl⟩ := Catalogue.listed ok
    refine ⟨⟨_,_,(Catalogue.length j) ▸ realize (Catalogue.widths j).1⟩,?_⟩
    intro b v m valid
    obtain ⟨yes,rfl,_⟩ := unique valid
    exact (minimum yes).1

end RCompress.Deflate.Coupled
