import RCompress.Algorithms.Reservation.FullFrontiers

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

abbrev Weights := Nat × Nat

def prior (a b : Weights) := a.2*b.1 ≤ b.2*a.1

def turn (q z : Point) : Weights := (z.excess-q.excess,q.writes-z.writes)

def prefers (a : Weights) (q z : Point) := weight a.1 a.2 q ≤ weight a.1 a.2 z

instance (a b : Weights) : Decidable (prior a b) := by unfold prior;infer_instance
instance (a : Weights) (q z : Point) : Decidable (prefers a q z) := by unfold prefers;infer_instance

variable {a b c : Weights} {q z : Point}

theorem ordered (ab : prior a b) (bc : prior b c) (live : 0 < b.1+b.2) : prior a c := by
  unfold prior at *
  rcases Nat.eq_zero_or_pos b.1 with zero|pos
  · rw [zero,Nat.mul_zero] at bc
    have eq : c.1 = 0 := by
      by_cases z : c.1 = 0
      · exact z
      have := Nat.mul_pos (by omega : 0 < b.2) (by omega : 0 < c.1)
      omega
    rw [eq,Nat.mul_zero];exact Nat.zero_le _
  · have left := Nat.mul_le_mul_right c.1 ab
    have right := Nat.mul_le_mul_left a.1 bc
    apply Nat.le_of_mul_le_mul_right _ pos
    grind

theorem left (a : Weights) (less : z.writes ≤ q.writes) (more : q.excess ≤ z.excess) :
    prefers a q z ↔ prior (turn q z) a := by
  have bill := Nat.sub_add_cancel less
  have charge := Nat.sub_add_cancel more
  simp only [prefers,weight,prior,turn]
  have paid := congrArg (fun x => a.1*x) bill
  have price := congrArg (fun x => a.2*x) charge
  rw [Nat.mul_add] at paid price
  rw [Nat.mul_comm (q.writes-z.writes)]
  omega

theorem right (a : Weights) (less : q.writes ≤ z.writes) (more : z.excess ≤ q.excess) :
    prefers a q z ↔ prior a (turn z q) := by
  have paid := congrArg (fun x => a.1*x) (Nat.sub_add_cancel less)
  have price := congrArg (fun x => a.2*x) (Nat.sub_add_cancel more)
  rw [Nat.mul_add] at paid price
  simp only [prefers,weight,prior,turn]
  rw [Nat.mul_comm (z.writes-q.writes)]
  omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
