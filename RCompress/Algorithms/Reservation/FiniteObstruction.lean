import RCompress.Algorithms.Reservation.ExpansionCount

namespace RCompress.LZ.Reservation

def obstruction (r d : Nat) := 32*d*4^(8*r)

theorem finite {p : Budget} {r d v : Nat} {xs : List Nat}
    (strict : r < 4*d) (traffic : Traffic p r d) (ok : Valid p v xs) :
    v < obstruction r d := by
  obtain ⟨i,step,size⟩ := climb strict traffic ok
  by_cases zero : v = 0
  · rw [zero,obstruction]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  · have pos : 0 < v := by omega
    have high := Nat.le_trans (Nat.mul_le_mul_right d (finalBill ok pos)) (traffic v pos)
    have bound : i ≤ 8*r := by
      apply Nat.le_of_mul_le_mul_right _ pos
      grind
    exact Nat.le_trans size (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 4) bound))

theorem impossible {p : Budget} {r d : Nat} (strict : r < 4*d)
    (traffic : Traffic p r d) (v : Nat) (large : obstruction r d ≤ v) :
    ¬∃ plan, Valid p v plan := by
  rintro ⟨_,yes⟩
  exact Nat.not_lt_of_ge large (finite strict traffic yes)

theorem noUniform {r d : Nat} (strict : r < 4*d) :
    ¬∀ v, ∃ p : Budget, Traffic p r d ∧ ∃ plan, Valid p v plan := by
  intro all
  obtain ⟨p,traffic,solution⟩ := all (obstruction r d)
  exact impossible strict traffic _ (Nat.le_refl _) solution

end RCompress.LZ.Reservation
