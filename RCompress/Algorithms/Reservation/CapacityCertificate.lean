import RCompress.Algorithms.Reservation.LimitedPotential

namespace RCompress.LZ.Reservation

namespace Joint

variable {h p r d x y s v : Nat} {xs : List Nat}

theorem scaleBound (pos : 0 < d) (failed : Short h p r d)
    (allowed : Can (ratio h p r d pos) x s y) : y+1 ≤ 4*(x+1) := by
  have cap := ceiling pos failed allowed
  have upper := Nat.mul_le_mul_right x (Nat.le_of_lt (constrained pos failed))
  apply Nat.le_of_mul_le_mul_right _ pos
  grind

theorem index (pos : 0 < d) (failed : Short h p r d) (ok : Valid (ratio h p r d pos) v xs) :
    ∃ i, i*v ≤ 6*d*d*xs.sum ∧ v+1 ≤ 48*r*d*4^i := by
  induction xs generalizing v with
  | nil =>
    have initial : 0 = v := ok.1.last
    have lo := failed.1
    have high := Nat.mul_pos (show 0 < r by omega) pos
    refine ⟨0,by simp,?_⟩
    rw [← initial,Nat.pow_zero,Nat.mul_one]
    grind
  | cons y xs ih =>
    have eq : y = v := ok.1.last
    subst v
    obtain ⟨pre,can⟩ := prior ok
    have bound := scaleBound pos failed can
    by_cases big : 12*r*d ≤ top xs
    · obtain ⟨i,old,span⟩ := ih pre
      refine ⟨i+1,?_,?_⟩
      · rw [List.sum_cons,Nat.add_comm y]
        exact progresses pos failed can big old
      · rw [Nat.pow_succ,← Nat.mul_assoc]
        have cost := Nat.mul_le_mul_right 4 span
        grind
    · refine ⟨0,by simp,?_⟩
      rw [Nat.pow_zero,Nat.mul_one]
      grind

end Joint

end RCompress.LZ.Reservation
