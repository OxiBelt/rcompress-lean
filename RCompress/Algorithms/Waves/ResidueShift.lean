import RCompress.Algorithms.Waves.ReverseOrder
import RCompress.Algorithms.Waves.DirectJump

namespace RCompress.LZ.Wave.Direct.Back

/-- Positive last occupancy, using one-based lanes. -/
def residual (k n : Nat) := (n-1)%k+1

variable {k n f w : Nat} {z : Back}

theorem split (pos : 0 < k) (live : 0 < n) :
    n = (n-1)/k*k + residual k n ∧ 1 ≤ residual k n ∧ residual k n ≤ k := by
  have h := Nat.div_add_mod (n-1) k
  rw [Nat.mul_comm k] at h
  have rem := Nat.mod_lt (n-1) pos
  unfold residual;omega

/-- Removing at most k elements saves one full charge precisely
    when the positive final residual is covered. -/
theorem shift (pos : 0 < k) (live : 0 < n) (le : f ≤ k) :
    rounds k (n-f) = if residual k n ≤ f then (n-1)/k else (n-1)/k+1 := by
  obtain ⟨eq,small,full⟩ := split pos live
  have upper : rounds k (n-f) ≤ (n-1)/k+1 := by
    rw [rounds_le pos,Nat.succ_mul];omega
  have works : rounds k (n-f) ≤ (n-1)/k ↔ residual k n ≤ f := by
    rw [rounds_le pos];omega
  have lower : (n-1)/k ≤ rounds k (n-f) := by
    apply Nat.le_of_not_gt
    intro short
    have base := LZ.capacity pos (n-f)
    have high := Nat.mul_le_mul_right k
      (show rounds k (n-f)+1 ≤ (n-1)/k from short)
    rw [Nat.succ_mul] at high;omega
  split <;> omega

theorem shift_value (ok : Good w z) (a : Carry) (pos : 0 < k) (live : 0 < n) :
    z.value (charge a k (n-1)) =
      a.issued+z.price+rounds k (n-min k z.room) := by
  have ⟨_,small,full⟩ := split pos live
  have h := ok.2
  rw [shift pos live (Nat.min_le_left ..)]
  change a.issued+(n-1)/k+1 +
      (if residual k n ≤ z.room then z.price-1 else z.price) = _
  split <;> split <;> omega

end RCompress.LZ.Wave.Direct.Back
