import RCompress.Algorithms.Reservation.CostIncrements

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

/-- Marginal price at a prior horizon. The argument is the lower
    of the two successive capacities. -/
def gain (s : Shape) (x : Nat) := fee s (x+1)-fee s x

theorem stepAll (s : Shape) (x : Nat) : fee s x = x+fee s (s.parent x) := by
  rcases Nat.eq_zero_or_pos x with z|live
  · subst x;rw [Levels.origin,Nat.zero_add]
  · exact feeStep s live

theorem positive (s : Shape) (x : Nat) : fee s x < fee s (x+1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have ⟨lo,hi⟩ := oneStep s x
    rw [stepAll s (x+1),stepAll s x]
    by_cases same : s.parent (x+1) = s.parent x
    · rw [same];omega
    have z : 0 < x := by
      have small : s.parent (x+1) < x+1 := smaller s (Nat.succ_pos x)
      omega
    have lt := ih _ (smaller s z)
    rw [show s.parent (x+1) = s.parent x+1 by omega]
    omega

theorem identity (s : Shape) (x : Nat) : fee s x + gain s x = fee s (x+1) :=
  Nat.add_sub_of_le (Nat.le_of_lt (positive s x))

theorem limits (s : Shape) (x : Nat) : 1 ≤ gain s x ∧ gain s x ≤ depth s (x+1) := by
  have := positive s x
  have := increment s x
  unfold gain
  omega

theorem strict (s : Shape) {x y : Nat} (lt : x < y) : fee s x < fee s y := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases eq : x = y
    · subst x;exact positive s y
    exact Nat.lt_trans (ih (by omega)) (positive s y)

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
