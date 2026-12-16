

import RCompress.Formats.Brotli.DistancePlan
import RCompress.Formats.Brotli.DistanceCutoff
import RCompress.Formats.Brotli.Code

namespace RCompress.Brotli.Singleton
open Wire Encode

abbrev ConfigId := Fin 4 × Fin 16
def configs := (List.finRange 4).flatMap fun post =>
  (List.finRange 16).map fun direct => ((post,direct) : ConfigId)

def params (large : Bool) (c : ConfigId) : Distances :=
  ⟨c.1.val,c.2.val*2^c.1.val,large⟩

def field (large : Bool) (c : ConfigId) := alphabetBits (params large c).alphabet

def fee (large : Bool) (c : ConfigId) (i : Index) :=
  field large c+(params large c).bits i.code

def legal (large : Bool) (c : ConfigId) (i : Index) (d : Nat) :=
  i.Valid (params large c) {} d

theorem has (m : ConfigId) : m ∈ configs := by
  exact List.mem_flatMap.mpr ⟨m.1,List.mem_finRange _,
    List.mem_map.mpr ⟨m.2,List.mem_finRange _,rfl⟩⟩

theorem entirety : configs.length = 64 ∧ configs.Nodup := by decide +kernel

theorem limits (large : Bool) (c : ConfigId) :
    (params large c).Physical ∧ (params large c).scale ≤ 8 := by
  have a := c.1.isLt
  have b := c.2.isLt
  have pow : 2^c.1.val ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : c.1.val ≤ 3)
  have := Nat.mul_le_mul (by omega : c.2.val ≤ 15) pow
  exact ⟨⟨by exact Nat.le_of_lt_succ a,this⟩,pow⟩

theorem envelope : ∀ p : Fin 4, ∀ b : Fin 16,
    6 ≤ field false (p,b) ∧ field false (p,b) ≤ 10 ∧
    8 ≤ field true (p,b) ∧ field true (p,b) ≤ 11 := by decide +kernel

end RCompress.Brotli.Singleton
