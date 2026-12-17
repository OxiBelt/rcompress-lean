import RCompress.Algorithms.Reservation.TradeSlope

namespace RCompress.LZ.Reservation

namespace Joint

def Efficient (h p r d : Nat) :=
  Feasible h p r d ∧ ∀ u v w,
    Feasible u v w d → u ≤ h → v ≤ p → w ≤ r → u = h ∧ v = p ∧ w = r

theorem onCurve {a d r : Nat} (lo : d < a) (hi : a ≤ 2*d) (paid : a*a = r*(a-d)) :
    Efficient a (a+d) r d := by
  have eq : speed a (a+d) d = a := by unfold speed;omega
  refine ⟨?_,?_⟩
  · rw [Feasible,eq]
    exact ⟨lo,Nat.le_of_eq paid⟩
  intro u v w feasible less fewer lower
  obtain ⟨pos,_,held,peak,work⟩ := rates feasible
  have improve := Nat.mul_le_mul_right (speed u v d-d) lower
  have same : speed u v d = a := by
    by_cases below : speed u v d < a
    · have no := smallerImpossible pos below hi paid
      omega
    omega
  rw [same] at work
  rw [paid] at work
  have le := Nat.le_of_mul_le_mul_right work (show 0 < a-d by omega)
  omega

theorem efficientScale {a d : Nat} (lo : d < a) (hi : a ≤ 2*d) :
    let m := a-d
    Efficient (a*m) ((a+d)*m) (a*a) (d*m) := by
  intro m
  have pos : 0 < m := Nat.sub_pos_of_lt lo
  rw [Nat.add_mul]
  apply onCurve (Nat.mul_lt_mul_of_pos_right lo pos)
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right m hi
  · rw [← Nat.sub_mul]
    unfold m
    grind

end Joint

end RCompress.LZ.Reservation
