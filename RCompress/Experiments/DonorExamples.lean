import RCompress.Cost.DonorSelection

namespace RCompress.Deflate.Variant.Donor
open LZ Wire RCompress.Deflate.Dynamic

def denseSource : Books :=
  ⟨List.replicate 227 8 ++ List.replicate 58 9,[1],by decide +kernel,by decide +kernel⟩

theorem dense_base : Base denseSource := by
  unfold Base CountsOK Legal
  decide +kernel

theorem dense_event : Events denseSource.ll denseSource.dd [.copy 1 258]
    (alternate denseSource 1 ++ emit denseSource.ll denseSource.dd none) := by
  apply Events.next
  · exact encoding.mpr (Or.inr ⟨_,rfl,⟨by decide,by decide,dense_base.2.2.2,
      show 0 < PrefixCode.width [1] (Band.find 1 offsets) by decide +kernel⟩,rfl⟩)
  · exact .endCode (encoding.mpr (Or.inl ⟨dense_base.2.1.1,rfl⟩))

theorem maximum (tax : Allowed denseSource → Nat) :
    (rows (tally [.copy 1 258]) tax).length = 569 := by
  rw [rows,List.length_map]
  decide +kernel

end RCompress.Deflate.Variant.Donor
