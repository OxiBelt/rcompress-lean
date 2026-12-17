import RCompress.Algorithms.Reservation.BudgetPotential
import RCompress.Algorithms.Reservation.ExtensionLimit

namespace RCompress.LZ.Reservation

def Traffic (p : Budget) (r d : Nat) :=
  ∀ k, 0 < k → (p.cap k).writes*d ≤ r*k

theorem nextBound {s x y r d : Nat} (strict : r < 4*d) (paid : (s+y)*d ≤ r*(x+1)) :
    y+1 ≤ 4*(x+1) := by
  have below := Nat.mul_lt_mul_of_pos_right strict (Nat.succ_pos x)
  have less : y*d < 4*(x+1)*d := by grind
  exact Nat.lt_of_mul_lt_mul_right less

theorem climb {p : Budget} {r d v : Nat} {xs : List Nat}
    (strict : r < 4*d) (traffic : Traffic p r d) (ok : Valid p v xs) :
    ∃ i, i*v ≤ 8*d*xs.sum ∧ v+1 ≤ 32*d*4^i := by
  induction xs generalizing v with
  | nil =>
    have zero : 0 = v := ok.1.last
    exact ⟨0,by simp,by simp;omega⟩
  | cons y xs ih =>
    have last : y = v := ok.1.last
    subst v
    obtain ⟨prev,used⟩ := prior ok
    let x := top xs
    have paid : (xs.sum+y)*d ≤ r*(x+1) :=
      Nat.le_trans (Nat.mul_le_mul_right d used.2.2.2) (traffic _ (Nat.succ_pos _))
    have next := nextBound strict paid
    by_cases large : 8*d ≤ x
    · obtain ⟨j,lo,hi⟩ := ih prev
      refine ⟨j+1,?_,?_⟩
      · rw [List.sum_cons,Nat.add_comm y]
        exact stepIndex strict paid large lo
      · rw [Nat.pow_succ,← Nat.mul_assoc]
        apply Nat.le_trans next
        rw [Nat.mul_comm 4]
        exact Nat.mul_le_mul_right _ hi
    · exact ⟨0,by simp,by rw [Nat.pow_zero,Nat.mul_one];omega⟩

end RCompress.LZ.Reservation
