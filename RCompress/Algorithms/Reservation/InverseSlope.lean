import RCompress.Algorithms.Reservation.MinimumOrigin

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p d x y z : Nat}

theorem component (room : d ≤ factor h p d) :
    factor h p d ≤ h ∧ d + factor h p d ≤ p := by
  unfold factor at *
  omega

theorem dominates (pos : 0 < d) (room : d ≤ factor h p d)
    (low : y*d ≤ factor h p d*(x+1)) : parent h p d y ≤ x := by
  obtain ⟨live,peak⟩ := component room
  have le := Nat.mul_le_mul_right (x+1) peak
  rw [inverse (Nat.lt_of_lt_of_le pos room)]
  exact ⟨Nat.le_trans low (Nat.mul_le_mul_right _ live),by grind⟩

theorem squeeze (good : Fits h p d x y) :
    y*d ≤ factor h p d*(x+1)+d := by
  have lt := good.2
  rcases Nat.le_total h (p-d) with left|right
  · rw [factor,Nat.min_eq_left left]
    have := good.1
    omega
  · rw [factor,Nat.min_eq_right right,Nat.sub_mul]
    rw [Nat.add_mul] at lt
    rw [Nat.mul_add d,Nat.mul_one,Nat.mul_comm d]
    omega

theorem contract (pos : 0 < d) (room : d ≤ factor h p d) (live : 0 < y) :
    parent h p d y * factor h p d < y*d ∧ parent h p d y < y := by
  have nonzero := Nat.mul_pos live pos
  have scale := Nat.lt_of_lt_of_le pos room
  have le := dominates pos room
    ((division scale ((y*d-1)/factor h p d)).mp (Nat.le_refl _))
  have bound := Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.div_mul_le_self _ _)
  have lt : parent h p d y * factor h p d < y*d := by omega
  exact ⟨lt,Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ room) lt)⟩

theorem monotone (room : 0 < factor h p d) (le : y ≤ z) :
    parent h p d y ≤ parent h p d z := by
  have ok := fits (y := z) room
  rw [inverse room]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ le) ok.1,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left le _)) ok.2⟩

end Inverse

end RCompress.LZ.Reservation
