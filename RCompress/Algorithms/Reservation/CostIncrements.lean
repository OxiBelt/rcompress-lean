import RCompress.Algorithms.Reservation.ParentLevels

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

def fee (s : Shape) (v : Nat) := (chain s v).sum

variable {s : Shape} {v n : Nat}

theorem feeZero (s : Shape) : fee s 0 = 0 := by rw [fee,chainZero];rfl

theorem feeStep (s : Shape) (live : 0 < v) :
    fee s v = v+fee s (s.parent v) := by
  rw [fee,chainStep s live,List.sum_cons,fee]

/-- Moving the horizon by a single unit changes the minimum bill
    by at most one unit per level of the new path. -/
theorem increment (s : Shape) (n : Nat) :
    fee s (n+1) ≤ fee s n + depth s (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [feeStep s (Nat.succ_pos n),depthStep s (Nat.succ_pos n)]
    rcases Nat.eq_zero_or_pos n with z|live
    · subst n
      have a : s.parent (0+1) = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (smaller s (Nat.succ_pos 0)))
      rw [a,feeZero,depthZero];omega
    · rw [feeStep s live]
      have ⟨lo,hi⟩ := oneStep s n
      by_cases same : s.parent (n+1) = s.parent n
      · rw [same];omega
      have step : s.parent (n+1) = s.parent n+1 := by omega
      rw [step]
      have recBill := ih _ (smaller s live)
      omega

end Levels

end Regret

end RCompress.LZ.Reservation
