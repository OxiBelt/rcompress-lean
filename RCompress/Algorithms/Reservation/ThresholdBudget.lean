import RCompress.Algorithms.Reservation.ThresholdSearch

namespace RCompress.LZ.Reservation

namespace Regret

def height (v : Nat) := if v ≤ 1 then 0 else (v-1).log2+1

theorem enough (v : Nat) : v-1 < 2^height v := by
  rw [height]
  split
  · rw [Nat.pow_zero];omega
  · exact Nat.lt_log2_self

theorem minimumHeight (v k : Nat) : height v ≤ k ↔ v-1 < 2^k := by
  rw [height]
  split
  · have := Nat.two_pow_pos k
    omega
  · exact Nat.log2_lt (by omega : v-1 ≠ 0)

theorem meter {f : Nat → Bool × Nat} {cap : Nat} (bound : ∀ i, (f i).2 ≤ cap)
    (lo span k : Nat) :
    let r := bisect f lo span k
    r.calls ≤ k ∧ r.probes ≤ r.calls*cap := by
  induction k generalizing lo span with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | succ k ih =>
    rw [bisect]
    split
    next => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    next =>
      dsimp only
      have cost := bound (lo+span/2)
      split
      next =>
        have recCost := ih lo (span/2)
        dsimp only [Report.bill]
        rw [Nat.succ_mul]
        exact ⟨Nat.succ_le_succ recCost.1,Nat.add_le_add recCost.2 cost⟩
      next =>
        have recCost := ih (lo+span/2+1) (span-span/2-1)
        dsimp only [Report.bill]
        rw [Nat.succ_mul]
        exact ⟨Nat.succ_le_succ recCost.1,Nat.add_le_add recCost.2 cost⟩

end Regret

end RCompress.LZ.Reservation
