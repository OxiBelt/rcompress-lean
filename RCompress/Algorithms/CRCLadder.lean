import RCompress.Algorithms.CRCCut

namespace RCompress.CRC

/-- Add the next translated basis vector before advancing the power. -/
def more (a : JumpSum) (m : Word) :=
  JumpSum.mk (product m a.power) (a.accum ^^^ a.power)

theorem more_eq (d q : Nat) :
    more (state d q) (multiplier d) = state d (q+1) := by
  simp only [more,state,multiplier_eq,image,← ticks_add,series]
  rw [Nat.mul_succ,Nat.mul_add,Nat.add_comm _ (8*d)]

theorem one (d : Nat) : JumpSum.mk (multiplier d) top = state d 1 := by
  rw [state,multiplier_eq,Nat.mul_one,series,series,Nat.mul_zero,Nat.mul_zero,ticks,BitVec.zero_xor]

def ladder (m : Word) (q : Nat) : JumpSum :=
  if q ≤ 1 then ⟨m,top⟩ else
    let a := ladder m (q/2)
    let b := link a a
    if q%2 = 0 then b else more b m
termination_by q
decreasing_by omega

theorem ladder_eq (d q : Nat) (pos : 0 < q) :
    ladder (multiplier d) q = state d q := by
  rw [ladder]
  split
  next => rw [one,show q = 1 by omega]
  next =>
    dsimp only
    rw [ladder_eq d (q/2) (by omega),link_eq]
    split
    next => rw [show q/2+q/2 = q by omega]
    next => rw [more_eq,show q/2+q/2+1 = q by omega]
termination_by q
decreasing_by omega

def shortFactor (d n : Nat) :=
  if n < d then multiplier n else
    let a := ladder (multiplier d) (n/d)
    let g := a.accum ^^^ a.power
    if n%d = 0 then g else jump (n%d) g

theorem short_eq (d n : Nat) (pos : 0 < d) : shortFactor d n = factor d n := by
  rw [shortFactor]
  split
  next h => rw [factor,ite_eq_left h]
  next h =>
    have ge := Nat.le_of_not_gt h
    dsimp only
    rw [factor_eq,ladder_eq _ _ (Nat.div_pos ge pos),series.eq_2 d top]
    split
    next z => rw [z,Nat.mul_zero,ticks];rfl
    next => rw [jump_eq];rfl

theorem shortPreserves (seed : Word) : LZ.Preserves (scheduleWith shortFactor) (run seed) :=
  preserves short_eq seed

end RCompress.CRC
