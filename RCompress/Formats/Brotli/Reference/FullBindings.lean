import RCompress.Formats.Brotli.Reference.FullPopulation

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat}
  {out raw : Bytes}

theorem overhead (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw) (low : raw.length < 2300000) :
    138+file.lz.length+wordCost file.tables+recipeCost file.tables ≤ raw.length ∧
    131100 ≤ wordCost file.tables ∧ 769 ≤ recipeCost file.tables := by
  obtain ⟨field,spell,eq⟩ := layout encoded
  have near : file.lz.length < 2300000 := by omega
  obtain ⟨num,d,member,full⟩ := structureNear h near
  have maps := mapFloor h.valid.2 num
  have cap := minimumPrefix h
  have fieldFloor : 4 ≤ field.length := by
    by_cases short : field.length ≤ 3
    · have count := spell.bounds.2
      have max := Nat.pow_le_pow_right (by decide : 0 < 128) short
      omega
    omega
  obtain ⟨w,atW,r,atR,wprice,rprice,_⟩ := sourced h.valid.2 h.low h.high member full
  exact ⟨by omega,Nat.le_trans wprice (oneCost Words.put atW),
    Nat.le_trans rprice (oneCost Recipes.put atR)⟩

theorem prefixConsequence (h : Beyond s large file n id out)
    (encoded : Shared.File.WireWord large file raw) (low : raw.length < 2300000) :
    file.lz.length+132007 ≤ raw.length := by
  have := overhead h encoded low
  omega

theorem needsFour {k : Nat} (n : 2097241 ≤ k) (m : k < 2300000) :
    (Varint.put k).length = 4 := by
  have hi : (Varint.put k).length ≤ 4 :=
    Varint.size_iff.mpr ⟨by decide,by omega⟩
  have neg : ¬ (Varint.put k).length ≤ 3 := by
    intro h
    have := (Varint.size_iff.mp h).2
    omega
  omega

end Boundary

end RCompress.Brotli.Singleton
