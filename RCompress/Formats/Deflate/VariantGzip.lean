import RCompress.Cost.VariantMinimum
import RCompress.Formats.Deflate.VariantShell
import RCompress.Formats.Gzip.Member

namespace RCompress.Deflate.Variant
open Wire

def gzip : Shell where
  opening xs := (Gzip.readHeader xs).map fun (_,r) => (⟨32768,[]⟩,r)
  head a xs := a = ⟨32768,[]⟩ ∧ ∃ h, Gzip.HeaderSpec h xs
  ending out := little 4 (CRC.digest4 out) ++ little 4 (Gzip.isize out)
  trailer out bs := ∃ crc size, LEField 4 (CRC.digest out) crc ∧
    LEField 4 (Gzip.isize out) size ∧ bs = crc++size
  starts := by
    intro xs a tail
    simp only [Option.map_eq_some_iff,Prod.exists,Gzip.read_iff,Prod.mk.injEq,Gzip.header_shape]
    constructor
    · rintro ⟨h,_,⟨ok,rfl⟩,rfl,rfl⟩;exact ⟨_,⟨rfl,h,ok,rfl⟩,rfl⟩
    · rintro ⟨_,⟨rfl,h,ok,rfl⟩,rfl⟩;exact ⟨_,_,⟨ok,rfl⟩,rfl,rfl⟩
  ends := by
    intro out bs
    have size : Gzip.isize out < 2^(8*4) := Nat.mod_lt _ (by decide)
    have fits : CRC.digest out < 2^(8*4) := CRC.bound _
    simp [leField_iff,CRC.digest4_eq,fits,size]

variable {out xs tail : Bytes} {k : Nat}

theorem gzip_base : gzip.Word (Stream .complete) out xs ↔ Gzip.Member out xs := by
  constructor
  · intro valid
    cases valid with
    | data head payload trailer =>
      obtain ⟨rfl,h,ok⟩ := head
      obtain ⟨c,n,sum,size,rfl⟩ := trailer
      rw [← List.append_assoc]
      exact .data ok payload sum size
  · intro ok
    cases ok with
    | @data h head raw crc size header payload sum len =>
      rw [List.append_assoc (head++raw)]
      exact .data (a := ⟨32768,[]⟩) ⟨rfl,h,header⟩ payload ⟨_,_,sum,len,rfl⟩

theorem member (got : Gzip.readMember k xs = some (out,tail)) :
    gzip.check k xs = some (out,tail) := by
  obtain ⟨len,_,valid,rfl⟩ := Gzip.member_iff.mp got
  exact Shell.exact.mpr ⟨len,_,Shell.included (gzip_base.mpr valid),rfl⟩

theorem min_size (ok : gzip.Word (File .complete) out xs) : 20 ≤ xs.length := by
  cases ok with
  | data head body tail =>
    obtain ⟨rfl,h,header⟩ := head
    obtain ⟨_,rfl⟩ := Gzip.header_shape.mp header
    obtain ⟨rs,word,_⟩ := body
    obtain ⟨c,n,sum,size,rfl⟩ := tail
    have := Gzip.header_min h
    have full := two_bytes word
    simp only [List.length_append,sum.1,size.1]
    omega

end RCompress.Deflate.Variant
