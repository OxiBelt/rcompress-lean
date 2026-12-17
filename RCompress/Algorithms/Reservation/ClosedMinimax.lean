import RCompress.Algorithms.Reservation.SafeMinimax
import RCompress.Algorithms.Reservation.BinaryPredecessor

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

theorem binary : Applies (fixed 2 3 4) twice := by
  constructor
  · intro x y paid can
    have bound := can.2.1
    rw [fixedCap] at bound
    exact bound
  · intro x xs best
    have reach := (attachment (by decide : 0 < 1)
      (by decide : Inverse.Safe 2 3 4 1)).reaches best
    have eq : capacity 2 3 1 x = 2*(x+1) := by simp only [capacity,Nat.div_one];omega
    change Can (fixed 2 3 4) x xs.sum (capacity 2 3 1 x) at reach
    rw [eq] at reach
    exact reach

theorem original (v : Nat) : chain twice v = Inverse.Binary.schedule v :=
  Reservation.unique (best binary v) (Inverse.doublesOptimal v)

theorem boundary (k : Nat) : edge twice k + 2 = 2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [edge,Nat.pow_succ 2 (k+1)]
    dsimp only [twice] at *
    omega

theorem count (v : Nat) : depth twice v = (v+1).log2 := by
  rw [depth,original,Inverse.Binary.length]
  rfl

theorem minimax (v : Nat) :
    Robust (fixed 2 3 4) v (emit twice v) (v-(v+1).log2) ∧
    (emit twice v).length = (v+1).log2 := by
  rw [emits,← count]
  exact ⟨certificate binary v,policyDepth _ _⟩

end Levels

end Regret

end RCompress.LZ.Reservation
