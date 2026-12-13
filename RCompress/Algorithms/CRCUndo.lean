import RCompress.Algorithms.CRCBackward

namespace RCompress.CRC

theorem highClear (x : Word) :
    (x ^^^ if x.getLsbD 31 then poly else 0#32).getLsbD 31 = false := by
  rw [BitVec.getLsbD_xor]
  cases x.getLsbD 31 <;> decide

theorem pushPop (x : Word) (low : Bool) (clean : x.getLsbD 31 = false) :
    (((x <<< 1) ^^^ if low then 1#32 else 0#32) >>> 1) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft]
  by_cases last : i = 31
  · subst i;rw [clean];cases low <;> simp
  · have le : 1+i < 32 := by omega
    cases low <;> simp [le]

theorem forwards (x : Word) : tick (untick x) = x := by
  have low : (untick x).getLsbD 0 = x.getLsbD 31 := by
    rw [untick]
    cases h : x.getLsbD 31 <;> simp
  rw [tick,low]
  simp only [untick,pushPop _ _ (highClear _),BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem forwardsMany (n : Nat) (x : Word) : ticks n (unticks n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [unticks]
    conv => lhs;arg 1;rw [Nat.add_comm k 1]
    rw [ticks_add,ih]
    exact forwards _

end RCompress.CRC
