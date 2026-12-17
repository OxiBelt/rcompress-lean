import RCompress.Algorithms.Reservation.RoundedGrowth

namespace RCompress.LZ.Reservation

namespace Joint

/-- Full, untruncated replacements preserve this work credit. -/
def Stable (a d x spent : Nat) := spent*(a-d) ≤ a*x

variable {d a h p r x spent : Nat}

theorem preserve (pos : 0 < d) (strict : d < a) (old : Stable a d x spent) :
    Stable a d (target a d x) (spent+target a d x) := by
  have low := (lower pos strict x).2
  have e : a-d+d = a := by omega
  have eq := congrArg (fun n => n*target a d x) e
  unfold Stable at *
  grind

theorem traffic (pos : 0 < d) (strict : d < a) (curve : a*a ≤ r*(a-d))
    (credit : Stable a d x spent) :
    (spent+target a d x)*d ≤ r*(x+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a-d by omega)
  have now := preserve pos strict credit
  unfold Stable at now
  have one := Nat.mul_le_mul_right d now
  have two := Nat.mul_le_mul_left a (rounded (a := a) pos x).1
  have three := Nat.mul_le_mul_right (x+1) curve
  grind

theorem canGrow (pos : 0 < d) (ok : Feasible h p r d)
    (credit : Stable (speed h p d) d x spent) :
    Can (ratio h p r d pos) x spent (target (speed h p d) d x) := by
  obtain ⟨more,_,store,over,bill⟩ := rates ok
  have limits := memory pos store over x
  rw [Can,meets]
  exact ⟨(lower pos more x).1,limits.1,limits.2,traffic pos more bill credit⟩

end Joint

end RCompress.LZ.Reservation
