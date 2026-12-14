import RCompress.Cost.ForecastQuestions

namespace RCompress.Zstd.Compact.Challenge
open Wire.Observation

theorem distinguish (y : Witness) (ok : stays y = true) : changed y.bytes ≠ changed large.bytes := by
  have diff : score y = 0 := eq_of_beq ok
  rw [changed,changed,fee,fee,baseline.2.2.1,diff]
  decide

theorem physical_lower {s : List Nat} (cert : Within physical changed large.bytes s) :
    7 ≤ s.length :=
  List.Nodup.length_le_of_subset (by decide : (wider.map Prod.fst).Nodup)
    (force cert wider space distinguish payload)

theorem trusted_lower {s : List Nat} (cert : Within cut changed large.bytes s) :
    6 ≤ s.length :=
  List.Nodup.length_le_of_subset (by decide : (required.map Prod.fst).Nodup)
    (force cert required sound distinguish control)

theorem exact_lower {s : List Nat} (cert : Within cut amount small.bytes s) :
    7 ≤ s.length := by
  have diff (y : Witness) (ok : (score y != 3) = true) : amount y.bytes ≠ amount small.bytes := by
    rw [fee,fee,baseline.2.2.2]
    simpa using ok
  exact List.Nodup.length_le_of_subset (by decide : (precise.map Prod.fst).Nodup)
    (force cert precise sound diff exact)

theorem witnesses :
    (∃ xs, cut xs ∧ ∀ s, Within physical changed xs s → 7 ≤ s.length) ∧
    (∃ xs, cut xs ∧ ∀ s, Within cut amount xs s → 7 ≤ s.length) :=
  ⟨⟨_,sound _ baseline.1,fun _ => physical_lower⟩,
   ⟨_,sound _ baseline.2.1,fun _ => exact_lower⟩⟩

end RCompress.Zstd.Compact.Challenge
