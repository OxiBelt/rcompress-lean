import RCompress.Formats.Brotli.Segmentation.ParallelPopcount

namespace RCompress.Brotli.Segment

namespace Joint

theorem shiftJoin (x y k : Nat) :
    (x ||| y) <<< k = (x <<< k) ||| (y <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_or]
  cases decide (i ≥ k) <;> rfl

theorem stripeJoin (s d n k : Nat) :
    stripe s d (n+k) = stripe s d n ||| (stripe s d k <<< (s*d*n)) := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    rw [Nat.succ_add,stripe,ih,shiftJoin,← Nat.shiftLeft_add,stripe,
      Nat.mul_succ,Nat.or_assoc]

/-- Build the repeated mask by doubling a single shared half. -/
def repeatMask (s d n : Nat) : Nat :=
  if n = 0 then 0 else
    let k := n/2
    let low := repeatMask s d k
    let both := low ||| (low <<< (s*d*k))
    if n%2 = 0 then both else (2^s-1) ||| (both <<< (s*d))
termination_by n
decreasing_by omega

theorem maskExact (s d n : Nat) : repeatMask s d n = stripe s d n := by
  rw [repeatMask]
  split
  next z => subst n;rfl
  next live =>
    dsimp only
    rw [maskExact s d (n/2),← stripeJoin]
    split
    next even => rw [show n/2+n/2 = n by omega]
    next odd =>
      have e : n/2+n/2+1 = n := by omega
      exact (congrArg (stripe s d) e)
termination_by n
decreasing_by omega

def steps (n : Nat) : Nat :=
  if n = 0 then 0 else steps (n/2)+1
termination_by n
decreasing_by omega

theorem depth (n k : Nat) : steps n ≤ k ↔ n < 2^k := by
  induction k generalizing n with
  | zero => rw [steps,Nat.pow_zero];split <;> omega
  | succ k ih =>
    rw [steps,Nat.pow_succ]
    split
    next zero => subst n;have := Nat.two_pow_pos k;omega
    next => rw [Nat.succ_le_succ_iff,ih];omega

end Joint

end RCompress.Brotli.Segment
