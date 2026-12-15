import RCompress.Spec.SurplusHistogram

namespace RCompress.Deflate.Surplus
open PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

def anchor (k : Nat) := 65519*k+30
def minimum (k : Nat) (merged : Bool) := anchor k + if merged then 0 else 2*k

theorem aggregates (merged : Bool) :
    weight scales ref (support merged) = 65519 ∧
      weight (units merged) ref (support merged) = 30 ∧
      mass 15 ref (support merged) = 2^15 + if merged then 0 else 1 := by
  cases merged <;> decide +kernel

theorem against {k : Nat} (pos : 0 < k) {merged : Bool} {ls : List Nat}
    (ok : Fits ls 15) (live : Required ls (support merged)) :
    minimum k merged ≤ weight (freq k merged) (width ls) (support merged) := by
  obtain ⟨constant,unit,cost⟩ := aggregates merged
  have bound := excess (stable pos merged) (unique _) ok live cost
  rw [linear,constant,unit,Nat.mul_comm k 65519] at bound
  unfold minimum anchor
  cases merged <;> simp at bound ⊢ <;> omega

theorem gain (k : Nat) : minimum k false = minimum k true + 2*k := by simp [minimum]

end RCompress.Deflate.Surplus
