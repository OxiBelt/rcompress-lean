import RCompress.Cost.NoAliasMix

namespace RCompress.Deflate.Variant.Examples
open Wire LZ RCompress.Deflate.Dynamic

def equalPrices : Books :=
  ⟨[2,3,4,5] ++ List.replicate 252 0 ++ [6] ++ List.replicate 27 0 ++ [1,6],
    [1],by decide +kernel,by decide +kernel⟩

def double := [Token.copy 1 258,Token.copy 1 258]

def mixed (b : Books) := alternate b 1 ++ (standard b 1 ++ emit b.ll b.dd none)

theorem equal_header :
    ∃ h, HeaderSpec .complete equalPrices h := by
  obtain ⟨h,_,ok⟩ := write_exists (b := equalPrices) (rule := .complete)
    (by unfold CountsOK;decide +kernel) (by decide +kernel)
  exact ⟨h,ok⟩

theorem tied : Tag equalPrices double (mixed equalPrices) 1 := by
  have d : equalPrices.dd.active (Band.find 1 offsets) := by
    change 0 < PrefixCode.width [1] (Band.find 1 offsets)
    decide +kernel
  have common : shared equalPrices 1 := ⟨by decide,by decide,d⟩
  have stop : equalPrices.ll.active 256 := by
    change 0 < PrefixCode.width equalPrices.literals 256
    decide +kernel
  exact .extra ((extra_iff ..).mpr ⟨common,by decide +kernel⟩)
    (.regular (item_encoding.mpr ⟨(strict_iff ..).mpr ⟨common,by decide +kernel⟩,rfl⟩)
      (.stop (item_encoding.mpr ⟨stop,rfl⟩)))

theorem separation :
    (mixed equalPrices).length = (shortest equalPrices double).length ∧
      (Learn.solve double).length < (mixed equalPrices).length :=
  ⟨Nat.le_antisymm ((tied.fixed_tie (by decide) (by decide +kernel)).mpr (by decide +kernel))
    (optimal (Tag.tagged.mpr ⟨_,tied⟩)).2,tied.dominated (by decide) (by decide +kernel)⟩

end RCompress.Deflate.Variant.Examples
