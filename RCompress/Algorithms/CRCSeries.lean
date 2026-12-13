import RCompress.Algorithms.CRCJump

namespace RCompress.CRC

/-- XOR the q translated deltas at byte spacings d, beginning at zero. -/
def series (d : Nat) (x : Word) : Nat → Word
  | 0 => 0#32
  | q+1 => series d x q ^^^ ticks (8*(d*q)) x

theorem ticks_zero (m : Nat) : ticks m 0#32 = 0#32 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ticks,tick_zero,ih]

theorem sumApply (d q : Nat) (x : Word) :
    product (series d top q) x = series d x q := by
  induction q with
  | zero => exact zeroProduct _
  | succ q ih => rw [series,xorProduct,image,ih,series]

theorem join (d m n : Nat) (x : Word) :
    series d x (m+n) = series d x m ^^^ ticks (8*(d*m)) (series d x n) := by
  induction n with
  | zero => rw [series.eq_1,ticks_zero,BitVec.xor_zero,Nat.add_zero]
  | succ n ih =>
    rw [Nat.add_succ,series,ih,series.eq_2 d x n,ticks_xor,
      Nat.mul_add d m n,Nat.mul_add 8,ticks_add,BitVec.xor_assoc]

theorem lead (d q : Nat) (x : Word) :
    series d x (q+1) = x ^^^ ticks (8*d) (series d x q) := by
  rw [Nat.add_comm q,join,Nat.mul_one,series,series,Nat.mul_zero,Nat.mul_zero,ticks,BitVec.zero_xor]

structure JumpSum where
  power : Word
  accum : Word
  deriving Repr,BEq

def state (d q : Nat) := JumpSum.mk (ticks (8*(d*q)) top) (series d top q)

def link (a b : JumpSum) :=
  JumpSum.mk (product a.power b.power) (a.accum ^^^ product a.power b.accum)

theorem link_eq (d m n : Nat) :
    link (state d m) (state d n) = state d (m+n) := by
  simp only [state,link,image,Nat.mul_add,ticks_add,join]

def sumPower (one : JumpSum) (n : Nat) : JumpSum :=
  if n = 0 then ⟨top,0#32⟩ else
    let prev := sumPower one (n/2)
    let square := link prev prev
    if n%2 = 0 then square else link square one
termination_by n
decreasing_by omega

theorem sumPower_eq (d n : Nat) :
    sumPower (state d 1) n = state d n := by
  rw [sumPower]
  split
  next h => subst n;rfl
  next =>
    dsimp only
    rw [sumPower_eq d (n/2),link_eq]
    split
    next => rw [show n/2+n/2 = n by omega]
    next => rw [link_eq,show n/2+n/2+1 = n by omega]
termination_by n
decreasing_by omega

def jumps (d q : Nat) := sumPower ⟨multiplier d,top⟩ q

theorem jumps_eq (d q : Nat) : jumps d q = state d q := by
  have eq : JumpSum.mk (multiplier d) top = state d 1 := by
    rw [state,multiplier_eq,Nat.mul_one,series,series,Nat.mul_zero,Nat.mul_zero,ticks,BitVec.zero_xor]
  rw [jumps,eq,sumPower_eq]

end RCompress.CRC
