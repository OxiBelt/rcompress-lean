import RCompress.Algorithms.Reservation.ScaledPotential

namespace RCompress.LZ.Reservation

namespace Joint

def Short (h p r d : Nat) := 4*d ≤ r ∧ ¬ Feasible h p r d

variable {h p r d x y s : Nat}

theorem constrained (pos : 0 < d) (fail : Short h p r d) :
    speed h p d < 2*d := by
  by_cases free : 2*d ≤ h ∧ 3*d ≤ p
  · exact False.elim (fail.2 ((doubling pos free.1 free.2).mpr fail.1))
  unfold speed
  omega

theorem gap (pos : 0 < d) (fail : Short h p r d) :
    let a := speed h p d
    2*a ≤ r ∧ r*a+1 ≤ a*a + r*d := by
  intro a
  have hi : a < 2*d := constrained pos fail
  have room := fail.1
  refine ⟨by omega,?_⟩
  by_cases large : d < a
  · have missing : ¬ a*a ≤ r*(a-d) := fun le => fail.2 ⟨large,le⟩
    rw [Nat.mul_sub] at missing
    omega
  · by_cases z : a = 0
    · rw [z,Nat.mul_zero]
      have := Nat.mul_pos (show 0 < r by omega) pos
      omega
    · have paid := Nat.mul_le_mul_left r (Nat.le_of_not_gt large)
      have := Nat.mul_pos (show 0 < a by omega) (show 0 < a by omega)
      omega

theorem ceiling (pos : 0 < d) (fail : Short h p r d)
    (allowed : Can (ratio h p r d pos) x s y) :
    y*d ≤ speed h p d*x + 3*d := by
  obtain ⟨lt,live,both,_⟩ := (and_congr_right (fun _ => meets ..)).mp allowed
  dsimp only at live both
  have hard := constrained pos fail
  have choices : speed h p d = h ∨ p ≤ speed h p d+d := by unfold speed at *;omega
  rcases choices with eq|le
  · rw [eq] at hard ⊢
    grind
  · have charged := Nat.mul_le_mul_right (x+1) le
    grind

end Joint

end RCompress.LZ.Reservation
