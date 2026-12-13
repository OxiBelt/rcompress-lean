import RCompress.Algorithms.CRCLanes

namespace RCompress.CRC

def untick (y : Word) : Word :=
  let lost := y.getLsbD 31
  ((y ^^^ if lost then poly else 0#32) <<< 1) ^^^ if lost then 1#32 else 0#32

theorem feedback (x : Word) : (tick x).getLsbD 31 = x.getLsbD 0 := by
  rw [tick,BitVec.getLsbD_xor,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_of_ge x _
    (by decide : 32 ≤ 1+31)]
  cases x.getLsbD 0 <;> decide

theorem back (x : Word) : untick (tick x) = x := by
  simp only [untick,feedback]
  simp only [tick,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases zero : i = 0
  · subst i
    cases h : x.getLsbD 0 <;> simp
  · have eq : 1+(i-1) = i := by omega
    cases x.getLsbD 0 <;> simp [hi,show ¬i < 1 by omega,eq,zero]

def unticks : Nat → Word → Word
  | 0, x => x
  | n+1, x => unticks n (untick x)

theorem rewind (n : Nat) (x : Word) : unticks n (ticks n x) = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv => lhs;arg 2;rw [Nat.add_comm k 1,ticks_add]
    change unticks (k+1) (tick (ticks k x)) = x
    rw [unticks,back,ih]

end RCompress.CRC
