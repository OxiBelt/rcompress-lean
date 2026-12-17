import RCompress.Algorithms.Reservation.MarkChanges

namespace RCompress.LZ.Reservation

namespace Marks

/-- Search [i,i+fuel) for the next one. On exhaustion return the
    first unchecked position. Count the actual bit probes. -/
def seekBit (b : Words) (i count : Nat) : Nat → Nat × Nat
  | 0 => (i,count)
  | k+1 => if marked b i then (i,count+1) else seekBit b (i+1) (count+1) k

variable {b : Words} {i k count j : Nat}

theorem got (lo : i ≤ j) (hi : j < i+k) (hit : marked b j)
    (skip : ∀ n, i ≤ n → n < j → marked b n = false) :
    seekBit b i count k = (j,count+(j+1-i)) := by
  induction k generalizing i count with
  | zero => omega
  | succ k ih =>
    rw [seekBit]
    rcases Nat.eq_or_lt_of_le lo with eq|lt
    · subst i;simp [hit]
    · rw [skip i (Nat.le_refl _) lt,ite_eq_right (by decide)]
      rw [ih lt (by omega) (by intros;apply skip <;> omega)]
      congr 1
      omega

theorem unmarked (empty : ∀ n, i ≤ n → n < i+k → marked b n = false) :
    seekBit b i count k = (i+k,count+k) := by
  induction k generalizing i count with
  | zero => rfl
  | succ k ih =>
    rw [seekBit,empty i (Nat.le_refl _) (by omega),ite_eq_right (by decide)]
    rw [ih (by intros;apply empty <;> omega)]
    congr 1 <;> omega

end Marks

end RCompress.LZ.Reservation
