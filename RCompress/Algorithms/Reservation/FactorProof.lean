import RCompress.Algorithms.Reservation.PriceConstraints

namespace RCompress.LZ.Reservation

/-- A factor t+1 with t positive. -/
def geometric (t : Nat) : Nat → List Nat
  | 0 => [1]
  | n+1 => (t+1)^(n+1)::geometric t n

def factorBudget (t : Nat) (pos : 0 < t) :=
  ratio ((t+1)*t) ((t+2)*t) ((t+1)*(t+1)) t pos

theorem exactSum (t n : Nat) : (geometric t n).sum*t + 1 = (t+1)^(n+1) := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric,List.sum_cons,Nat.add_mul,Nat.add_assoc,ih,Nat.pow_succ (t+1) (n+1)]
    grind

theorem factorSchedule (t : Nat) (pos : 0 < t) (n : Nat) :
    Valid (factorBudget t pos) ((t+1)^n) (geometric t n) := by
  induction n with
  | zero =>
    apply more (start _)
    rw [Can,factorBudget,meets]
    simp
    grind
  | succ n ih =>
    apply more ih
    rw [Can,factorBudget,meets]
    dsimp only
    let x := (t+1)^n
    have gt : 0 < x := Nat.pow_pos (by omega)
    have more : x < (t+1)^(n+1) := by
      rw [Nat.pow_succ,Nat.mul_succ]
      have inc : 0 < x*t := Nat.mul_pos gt pos
      change x < x*t+x;omega
    refine ⟨more,?_,?_,?_⟩
    · rw [Nat.pow_succ];grind
    · rw [Nat.pow_succ];grind
    · have total := exactSum t (n+1)
      rw [geometric,List.sum_cons,Nat.add_comm ((t+1)^(n+1)),
        Nat.pow_succ (t+1) (n+1),Nat.pow_succ] at total
      grind

theorem bestFactor {t : Nat} (pos : 0 < t) :
    4*t ≤ (t+1)*(t+1) ∧ (4*t = (t+1)*(t+1) ↔ t = 1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le pos
  have gap : (1+d+1)*(1+d+1) = 4*(1+d) + d*d := by grind
  rw [gap]
  simp [Nat.mul_eq_zero]

end RCompress.LZ.Reservation
