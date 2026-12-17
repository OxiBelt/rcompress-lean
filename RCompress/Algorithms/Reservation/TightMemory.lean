import RCompress.Algorithms.Reservation.CapacityCertificate
import RCompress.Algorithms.Reservation.UniformThreshold

namespace RCompress.LZ.Reservation

namespace Joint

def fence (r d : Nat) := 48*r*d*4^(6*d*r)

theorem finite {h p r d v : Nat} {xs : List Nat} (pos : 0 < d)
    (failed : Short h p r d) (ok : Valid (ratio h p r d pos) v xs) :
    v < fence r d := by
  obtain ⟨i,potential,ceil⟩ := index pos failed ok
  by_cases z : v = 0
  · have rate := failed.1
    have nonzero : 0 < r := by omega
    rw [z,fence]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) nonzero) pos)
      (Nat.pow_pos (by decide))
  · have large : 0 < v := by omega
    have high := Nat.le_trans (Nat.mul_le_mul_right d (finalBill ok large))
      (charged h p r d pos v large)
    have limit : i ≤ 6*d*r := by
      have fee := Nat.mul_le_mul_left (6*d) high
      apply Nat.le_of_mul_le_mul_right _ large
      grind
    exact Nat.le_trans ceil (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 4) limit))

theorem necessary {h p r d : Nat} (pos : 0 < d) (all : Uniform h p r d pos) :
    Feasible h p r d := by
  by_cases low : r < 4*d
  · exact False.elim (noUniform low (fun v => ⟨_,charged h p r d pos,all v⟩))
  apply Decidable.byContradiction
  intro missing
  obtain ⟨xs,ok⟩ := all (fence r d)
  exact Nat.lt_irrefl _ (finite pos ⟨Nat.le_of_not_gt low,missing⟩ ok)

end Joint

end RCompress.LZ.Reservation
