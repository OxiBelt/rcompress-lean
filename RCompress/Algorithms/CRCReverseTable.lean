import RCompress.Algorithms.CRCUndo

namespace RCompress.CRC

def backwards := ((List.range 256).map fun i =>
  unticks 8 (BitVec.ofNat 32 i <<< 24)).toArray

def reverseByte (x : Word) :=
  (x <<< 8) ^^^ backwards[(x >>> 24).toNat]?.getD 0

theorem discard (x : Word) :
    ticks 8 (x <<< 8) ^^^ ((x >>> 24) <<< 24) = x := by
  rw [ticks_low_zero 8 _ (by intro i hi;simp [hi])]
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases lo : i < 24
  · simp [hi,lo,show 8+i < 32 by omega]
  · simp [hi,lo,show ¬8+i < 32 by omega,show 24+(i-24) = i by omega]

theorem capacity : backwards.size = 256 := by simp [backwards]

theorem reverse_eq (x : Word) : reverseByte x = unticks 8 x := by
  have lt : (x >>> 24).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have := x.isLt
    omega
  have eq : ticks 8 (reverseByte x) = x := by
    simp only [reverseByte,backwards,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range lt,Option.map_some,Option.getD_some,BitVec.ofNat_toNat,
      BitVec.setWidth_eq,ticks_xor,forwardsMany,discard]
  exact (rewind 8 _).symm.trans (congrArg (unticks 8) eq)

end RCompress.CRC
