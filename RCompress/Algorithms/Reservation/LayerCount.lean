import RCompress.Algorithms.Reservation.UniformSchedule

namespace RCompress.LZ.Reservation

namespace Joint

def iterate (a d : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iterate a d n (target a d x)

def interval (a d : Nat) := (d-1)/(a-d)+1

variable {a d : Nat}

theorem splitSteps (a d j k x : Nat) :
    iterate a d (j+k) x = iterate a d k (iterate a d j x) := by
  induction j generalizing x with
  | zero => simp [iterate]
  | succ j ih => rw [Nat.succ_add,iterate,iterate,ih]

theorem growthFloor (pos : 0 < d) (above : d < a) (n x : Nat) :
    x*d + n*((a-d)*x) ≤ iterate a d n x*d := by
  induction n generalizing x with
  | zero => simp [iterate]
  | succ n ih =>
    have e := lower pos above x
    have one := ih (target a d x)
    have two := Nat.mul_le_mul_left n (Nat.mul_le_mul_left (a-d) (Nat.le_of_lt e.1))
    have eq : a-d+d = a := by omega
    have cost := congrArg (fun z => z*x) eq
    rw [iterate]
    grind

theorem longEnough (pos : 0 < d) (above : d < a) :
    d ≤ interval a d * (a-d) ∧ interval a d ≤ d := by
  have high := Nat.div_le_self (d-1) (a-d)
  have ok : d-1 < interval a d * (a-d) :=
    (Nat.div_lt_iff_lt_mul (show 0 < a-d by omega)).mp (Nat.lt_succ_self _)
  unfold interval at *
  omega

theorem twice (pos : 0 < d) (above : d < a) (x : Nat) :
    2*x ≤ iterate a d (interval a d) x := by
  have low := growthFloor pos above (interval a d) x
  have size := Nat.mul_le_mul_right x (longEnough pos above).1
  apply Nat.le_of_mul_le_mul_right _ pos
  grind

theorem exponential (pos : 0 < d) (above : d < a) (n x : Nat) :
    2^n*x ≤ iterate a d (interval a d*n) x := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [Nat.mul_succ,splitSteps,Nat.pow_succ]
    have le := twice pos above (iterate a d (interval a d*n) x)
    have scale := Nat.mul_le_mul_left 2 ih
    grind

end Joint

end RCompress.LZ.Reservation
