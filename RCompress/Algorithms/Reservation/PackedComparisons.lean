import RCompress.Algorithms.Reservation.ExactSupport
import RCompress.Algorithms.Reservation.DominatingPolicy

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def Global (v : Nat) (q : Point) :=
  ∃ a b, 0 < a+b ∧ ∀ xs, Valid (fixed 2 3 4) v xs →
    weight a b q ≤ weight a b (observe (fixed 2 3 4) v xs)

theorem global (v : Nat) (q : Point) : check q (profile v) ↔ Global v q := by
  rw [exactSupport]
  constructor
  · rintro ⟨a,b,pos,best⟩
    refine ⟨a,b,pos,?_⟩
    intro xs valid
    obtain ⟨z,mem,price,loss⟩ := covered binary valid
    have live : z ∈ profile v := by rwa [all]
    exact Nat.le_trans (best z live)
      (Nat.add_le_add (Nat.mul_le_mul_left a price) (Nat.mul_le_mul_left b loss))
  · rintro ⟨a,b,pos,best⟩
    refine ⟨a,b,pos,?_⟩
    intro z mem
    obtain ⟨xs,eff,rfl⟩ := sound.mp mem
    exact best _ eff.1

theorem windowChoices (q : Point) (mem : q ∈ profile window) :
    Global window q ↔ q = low ∨ q = high := by
  rw [← global]
  rw [four] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rw [four] <;> decide

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
