import RCompress.Algorithms.Reservation.BinaryPredecessor

namespace RCompress.LZ.Reservation

namespace Inverse

namespace Binary

def ones (n : Nat) := (List.range (n.log2+1)).countP n.testBit

theorem halfOnes (n : Nat) (live : 2 ≤ n) :
    ones n = ones (n/2) + n%2 := by
  have lift : n.testBit ∘ Nat.succ = (n/2).testBit := by
    funext i
    exact Nat.testBit_succ n i
  rw [ones,List.range_succ_eq_map,List.countP_cons,List.countP_map,
    lift,logHalf live,ones,Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem invoice (v : Nat) :
    (schedule v).sum + ones (v+1) + depth v = 2*v+1 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;decide
    have old := ih _ (drop v live)
    rw [step v live,List.sum_cons,shorter v live,halfOnes (v+1) (by omega),
      ← shifted v live]
    have := shifted v live
    omega

def price (v : Nat) := 2*v+1 - ones (v+1) - depth v

theorem value (v : Nat) : (schedule v).sum = price v := by
  have := invoice v
  unfold price
  omega

theorem lowerBound {v : Nat} {xs : List Nat} (valid : Valid (fixed 2 3 4) v xs) :
    price v ≤ xs.sum ∧ depth v ≤ xs.length := by
  rw [← value,← length]
  exact (exact (by decide : 0 < 1) (by decide : Safe 2 3 4 1) v).2.2 xs valid

end Binary

end Inverse

end RCompress.LZ.Reservation
