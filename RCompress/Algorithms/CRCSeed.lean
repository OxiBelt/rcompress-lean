import RCompress.Algorithms.CRCBackward

namespace RCompress.CRC

def assemble : Bytes → Word
  | [] => 0#32
  | b :: bs => byte b ^^^ (assemble bs <<< 8)

theorem above (b : UInt8) {i : Nat} (le : 8 ≤ i) : (byte b).getLsbD i = false := by
  have e := congrArg (fun x : Word => x.getLsbD (i-8)) (byte_shift b)
  simpa only [BitVec.getLsbD_ushiftRight,Nat.add_sub_of_le le,BitVec.getLsbD_zero] using e

theorem spanBits (xs : Bytes) {i : Nat} (le : 8*xs.length ≤ i) :
    (assemble xs).getLsbD i = false := by
  induction xs generalizing i with
  | nil => simp [assemble]
  | cons b xs ih =>
    rw [List.length_cons,Nat.mul_succ] at le
    rw [assemble,BitVec.getLsbD_xor,above b (by omega),BitVec.getLsbD_shiftLeft,ih (by omega)]
    simp

theorem spilled (xs : Bytes) (limit : xs.length ≤ 3) :
    ticks 8 (assemble xs <<< 8) = assemble xs := by
  have lo : ∀ i < 8, (assemble xs <<< 8).getLsbD i = false := by
    intro i hi;simp [hi]
  rw [ticks_low_zero 8 _ lo]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]
  by_cases fit : 8+i < 32
  · simp [fit]
  · simp [spanBits xs (by omega : 8*xs.length ≤ i)]

theorem packedEq (s : Word) (xs : Bytes) (limit : xs.length ≤ 4) :
    run s xs = ticks (8*xs.length) (s ^^^ assemble xs) := by
  induction xs generalizing s with
  | nil => simp [run,assemble,ticks]
  | cons b xs ih =>
    rw [List.length_cons] at limit
    change run (step s b) xs = _
    rw [ih _ (by omega),List.length_cons,Nat.mul_succ,ticks_add,assemble,
      ← BitVec.xor_assoc,ticks_xor 8,spilled xs (by omega)]
    rfl

end RCompress.CRC
