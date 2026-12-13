import RCompress.Algorithms.CRCReverseTable
import RCompress.Algorithms.CRCPrefix

namespace RCompress.CRC

def rewindBytes : Nat → Word → Word
  | 0, x => x
  | d+1, x => rewindBytes d (reverseByte x)

def blankBytes : Nat → Word → Word
  | 0, x => x
  | r+1, x => blankBytes r (update x 0)

theorem undo_add (n k : Nat) (x : Word) :
    unticks (n+k) x = unticks n (unticks k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,unticks,ih,unticks]

theorem rewindBytes_eq (d : Nat) (x : Word) :
    rewindBytes d x = unticks (8*d) x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [rewindBytes,ih,reverse_eq,Nat.mul_succ,undo_add]

theorem blankBytes_eq (r : Nat) (x : Word) :
    blankBytes r x = ticks (8*r) x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [blankBytes,ih,update_eq,step,show byte 0 = 0#32 by rfl,BitVec.xor_zero,
      Nat.mul_succ,ticks_add]

def viaBytes (d r : Nat) (p s : Word) :=
  blankBytes r (p ^^^ lowWord (8*r) (p ^^^ rewindBytes d s))

theorem viaBytes_eq (d r : Nat) (p s : Word) : viaBytes d r p s = interior d r p s := by
  rw [viaBytes,blankBytes_eq,rewindBytes_eq,interior]

theorem viaBytes_ok (xs : Bytes) (p : Word) (short : xs.length ≤ 4) {r : Nat}
    (fit : r ≤ xs.length) : viaBytes xs.length r p (run p xs) = run p (xs.take r) := by
  rw [viaBytes_eq,recover _ _ short fit]

end RCompress.CRC
