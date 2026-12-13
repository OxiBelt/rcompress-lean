import RCompress.Algorithms.CRCSeed

namespace RCompress.CRC

theorem lowAssembled (xs : Bytes) (r : Nat) :
    lowWord (8*r) (assemble xs) = assemble (xs.take r) := by
  induction xs generalizing r with
  | nil =>
    apply BitVec.eq_of_getLsbD_eq;intro i _
    simp [low_bit,assemble]
  | cons b bs ih =>
    cases r with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq;intro i _
      simp [low_bit,assemble]
    | succ r =>
      rw [List.take_succ_cons,assemble,assemble,← ih]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [low_bit,BitVec.getLsbD_xor,BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_shiftLeft,low_bit,Nat.mul_succ]
      by_cases lt : i < 8
      · simp [lt,show i < 8*r+8 by omega]
      · have eq : i-8 < 8*r ↔ i < 8*r+8 := by omega
        rw [above b (by omega : 8 ≤ i)]
        simp [lt,hi,eq]

def interior (d r : Nat) (p s : Word) :=
  let block := p ^^^ unticks (8*d) s
  ticks (8*r) (p ^^^ lowWord (8*r) block)

theorem recover (xs : Bytes) (p : Word) (short : xs.length ≤ 4) {r : Nat} (fit : r ≤ xs.length) :
    interior xs.length r p (run p xs) = run p (xs.take r) := by
  rw [interior,packedEq p xs short,rewind,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,
    lowAssembled,packedEq _ _ (by rw [List.length_take];omega),List.length_take,Nat.min_eq_left fit]

end RCompress.CRC
