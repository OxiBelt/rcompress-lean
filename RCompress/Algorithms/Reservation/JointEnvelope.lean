import RCompress.Algorithms.Reservation.Undominated

namespace RCompress.LZ.Reservation

namespace Joint

/-- A rational comparison may refine the denominator to compare with a
    competing policy without rounding its coordinates. -/
def Pareto (h p r d : Nat) :=
  ∀ m : Nat, 0 < m → Efficient (h*m) (p*m) (r*m) (d*m)

theorem dominates {h p r d : Nat} (ok : Feasible h p r d) :
    let a := speed h p d
    let m := a-d
    0 < m ∧ Efficient (a*m) ((a+d)*m) (a*a) (d*m) ∧
      a*m ≤ h*m ∧ (a+d)*m ≤ p*m ∧ a*a ≤ r*m := by
  obtain ⟨lo,hi,held,peak,price⟩ := rates ok
  exact ⟨Nat.sub_pos_of_lt lo,efficientScale lo hi,Nat.mul_le_mul_right _ held,
    Nat.mul_le_mul_right _ (by omega),price⟩

theorem exactPareto (h p r d : Nat) :
    Pareto h p r d ↔ d < h ∧ h ≤ 2*d ∧ p = h+d ∧ h*h = r*(h-d) := by
  constructor
  · intro permanent
    have ok := (permanent 1 (by decide)).1
    simp only [Nat.mul_one] at ok
    obtain ⟨pos,atCurve,held,peak,price⟩ := dominates ok
    obtain ⟨one,two,three⟩ := (permanent _ pos).2 _ _ _ atCurve.1 held peak price
    have eq := Nat.eq_of_mul_eq_mul_right pos one
    have eq' := Nat.eq_of_mul_eq_mul_right pos two
    obtain ⟨lo,hi,_,_,_⟩ := rates ok
    rw [eq] at lo hi eq' three
    exact ⟨lo,hi,eq'.symm,three⟩
  · rintro ⟨lo,hi,rfl,paid⟩ m pos
    rw [Nat.add_mul]
    apply onCurve (Nat.mul_lt_mul_of_pos_right lo pos)
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hi
    · rw [← Nat.sub_mul]
      have scale := congrArg (fun x => x*(m*m)) paid
      grind

end Joint

end RCompress.LZ.Reservation
