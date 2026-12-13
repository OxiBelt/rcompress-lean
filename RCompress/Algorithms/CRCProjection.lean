import RCompress.Algorithms.CRCTableInterior
import RCompress.Algorithms.CRCSeries

namespace RCompress.CRC.Project

def head (x : Word) := (x >>> 24).toNat

def inject (i : Nat) : Word := BitVec.ofNat 32 i <<< 24

theorem head_lt (x : Word) : head x < 256 := by
  rw [head,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have := x.isLt;omega

theorem backward_linear (n : Nat) (x y : Word) :
    unticks n (x ^^^ y) = unticks n x ^^^ unticks n y := by
  have t := ticks_xor n (unticks n x) (unticks n y)
  rw [forwardsMany,forwardsMany] at t
  exact (congrArg (unticks n) t.symm).trans (rewind n _)

theorem low_linear (n : Nat) (x y : Word) :
    lowWord n (x ^^^ y) = lowWord n x ^^^ lowWord n y := by
  apply BitVec.eq_of_getLsbD_eq;intro i _
  rw [low_bit,BitVec.getLsbD_xor,BitVec.getLsbD_xor,low_bit,low_bit]
  by_cases h : i < n <;> simp [h]

def slice (r : Nat) (s : Word) := ticks (8*r) (lowWord (8*r) s)

theorem slice_linear (r : Nat) (x y : Word) :
    slice r (x ^^^ y) = slice r x ^^^ slice r y := by
  rw [slice,low_linear,ticks_xor];rfl

theorem drops {r d : Nat} (le : r ≤ d) (x : Word) :
    slice r (x <<< (8*d)) = 0#32 := by
  have zero : lowWord (8*r) (x <<< (8*d)) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq;intro i _
    rw [low_bit,BitVec.getLsbD_shiftLeft]
    by_cases h : i < 8*r
    · simp [h,show i < 8*d by omega]
    · simp [h]
  rw [slice,zero,ticks_zero]

theorem project (d r : Nat) (p s : Word) :
    interior d r p s = (p >>> (8*r)) ^^^ slice r (unticks (8*d) s) := by
  rw [interior,low_linear,ticks_xor,ticks_xor,separate p (8*r)]
  simp only [BitVec.xor_assoc]
  rw [← BitVec.xor_assoc (ticks _ (lowWord _ p)),BitVec.xor_self,BitVec.zero_xor]
  rfl

end RCompress.CRC.Project
