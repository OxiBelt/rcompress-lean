import RCompress.Algorithms.GuardEngine

namespace RCompress.Deflate.Screen.Residual
open LZ

def maskByte (i : Label) := UInt8.ofNat (Wire.value ((List.range 8).map (showAt i)))

def get (m : UInt8) (p : Nat) := m.toNat.testBit (p%8)

theorem atBit (bs : Wire.Bits) (i : Nat) :
    (Wire.value bs).testBit i = bs[i]?.getD false := by
  induction bs generalizing i with
  | nil => simp [Wire.value]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [Wire.value]
    | succ i =>
      rw [Nat.testBit_succ,Wire.value,show (b.toNat+2*Wire.value bs)/2 = Wire.value bs by
        cases b <;> simp <;> omega,ih]
      rfl

theorem readMask (i : Label) (p : Nat) : get (maskByte i) p = showAt i p := by
  have small := Wire.value_bound ((List.range 8).map (showAt i))
  rw [List.length_map,List.length_range] at small
  rw [get,maskByte,UInt8.toNat_ofNat',Nat.mod_eq_of_lt small,atBit,List.getElem?_map,
    List.getElem?_range (by omega),Option.map_some,Option.getD_some]
  simp only [showAt,reply,check]
  rw [show ((value i).phase+p%8)%8 = ((value i).phase+p)%8 by omega]

end RCompress.Deflate.Screen.Residual
