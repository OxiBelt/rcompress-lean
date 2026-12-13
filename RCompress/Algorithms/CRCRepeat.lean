import RCompress.Algorithms.CRCSeries
import RCompress.Algorithms.CopyCycles

namespace RCompress.CRC

/-- Change in prefix state after q+1 traversals of the same period. -/
theorem span (xs : Bytes) (s : Word) (q : Nat) :
    run (run s xs) (LZ.cycles xs q) ^^^ s =
      series xs.length (run s xs ^^^ s) (q+1) := by
  induction q with
  | zero => rw [lead,series,ticks_zero,BitVec.xor_zero];rfl
  | succ q ih =>
    rw [LZ.cycles,append,stepDelta _ s xs,ih,jump_eq,lead _ (q+1)]
    rw [BitVec.xor_assoc,BitVec.xor_comm _ s,← BitVec.xor_assoc]

/-- Coefficient for a copy with fixed distance and length.
    The non-overlap branch bypasses all period synthesis. -/
def factor (d n : Nat) : Word :=
  if n < d then multiplier n else
    jump (n%d) (jumps d (n/d+1)).accum

theorem factor_eq (d n : Nat) :
    factor d n = ticks (8*(n%d)) (series d top (n/d+1)) := by
  rw [factor]
  split
  next h =>
    rw [multiplier_eq,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,lead,series,ticks_zero,BitVec.xor_zero]
  next => rw [jump_eq,jumps_eq,state]

def copy (d n : Nat) (before after part : Word) : Word :=
  part ^^^ product (factor d n) (after ^^^ before)

theorem copy_eq (h xs : Bytes) (pos : 0 < xs.length) (s : Word) (n : Nat) :
    copy xs.length n s (run s xs) (run s (xs.take (n%xs.length))) =
      run (run s xs) (LZ.periodic (h++xs) xs.length n) := by
  rw [LZ.spell h xs pos,append,stepDelta (run _ _) s (xs.take _),span,jump_eq,
    List.length_take,Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ pos)),
    copy,factor_eq,action,sumApply]

end RCompress.CRC
