import RCompress.Algorithms.Reservation.GrowthLaw
import RCompress.Algorithms.Reservation.InverseSlope

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

/-- Maximum destination under the two memory invoices alone. -/
def capacity (h b d x : Nat) :=
  min (h*(x+1)/d) (b*(x+1)/d-x)

variable {h b d x y : Nat}

theorem equals (pos : 0 < d) (room : d ≤ Inverse.factor h b d) :
    y ≤ capacity h b d x ↔ Inverse.Fits h b d x y := by
  have peak := (Inverse.component room).2
  have current : x ≤ b*(x+1)/d := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm x]
    exact Nat.mul_le_mul (by omega) (Nat.le_succ _)
  rw [capacity,Nat.le_min,Inverse.Fits,← Nat.le_div_iff_mul_le pos,← Nat.le_div_iff_mul_le pos]
  omega

theorem increased (pos : 0 < d) (room : d ≤ Inverse.factor h b d) (x : Nat) :
    x < capacity h b d x := by
  apply (equals pos room).mpr
  apply (Inverse.inverse (Nat.lt_of_lt_of_le pos room)).mp
  apply Inverse.dominates pos room
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ room

theorem later (pos : 0 < d) (room : d ≤ Inverse.factor h b d) (lt : x < y) :
    capacity h b d x < capacity h b d y := by
  let v := capacity h b d x
  have ⟨held,peak⟩ := Inverse.component room
  have old : Inverse.Fits h b d x v := (equals pos room).mp (Nat.le_refl _)
  obtain ⟨live,used⟩ := old
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have growth := Nat.mul_le_mul_right k (show d ≤ h by omega)
  have transient := Nat.mul_le_mul_right k (show 2*d ≤ b by omega)
  have next : v+k ≤ capacity h b d y := by
    rw [equals pos room,Inverse.Fits]
    rw [show y+1 = x+1+k by omega,show y+(v+k) = (x+v)+(k+k) by omega,
      Nat.add_mul,Nat.add_mul, Nat.add_mul k, Nat.mul_add h (x+1),Nat.mul_add b (x+1)]
    rw [Nat.mul_comm k d]
    rw [Nat.mul_assoc 2] at transient
    omega
  change v < _
  omega

def rational (h b d : Nat) (pos : 0 < d) (room : d ≤ Inverse.factor h b d) : Shape where
  high := capacity h b d
  parent := Inverse.parent h b d
  grows := increased pos room
  strict := later pos room
  adjoint _ _ := (Inverse.inverse (Nat.lt_of_lt_of_le pos room)).trans (equals pos room).symm

end Levels

end Regret

end RCompress.LZ.Reservation
