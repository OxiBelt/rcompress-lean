import RCompress.Formats.Brotli.Segmentation.ShortPrefixCost
import RCompress.Core.Reservoir

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- A pair of start masks in one 64-bit word. The logical base
    length is supplied by the copy command. -/
def packMasks (s f : List Bool) := UInt64.ofNat (Wire.value (s++f))

def readMask (word : UInt64) (n : Nat) : Rewrite → List Bool
  | .shift _ => Wire.low n (word.toNat % 2^n)
  | .ferment => Wire.low n (word.toNat / 2^n)

theorem unpacked {s f : List Bool} {n : Nat} (a : s.length = n) (b : f.length = n)
    (fit : n ≤ 32) :
    (packMasks s f).toNat = Wire.value s + 2^n * Wire.value f := by
  have le := Wire.value_bound (s++f)
  rw [List.length_append,a,b] at le
  have max := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n+n ≤ 64)
  rw [packMasks,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le le max),
    Wire.value_append,a]

theorem captured {s f : List Bool} {n : Nat} (a : s.length = n) (b : f.length = n)
    (fit : n ≤ 32) (op : Rewrite) :
    readMask (packMasks s f) n op = match op with
    | .shift _ => s
    | .ferment => f := by
  have h : Wire.value s < 2^n := by rw [← a];exact Wire.value_bound _
  cases op with
  | ferment =>
    rw [readMask,unpacked a b fit,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt h,Nat.zero_add,← b,Wire.low_value]
  | shift p =>
    rw [readMask,unpacked a b fit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,← a,Wire.low_value]

def snapshot (m : Layout) (xs : Bytes) :=
  let rs := prepare m (chunks xs)
  let bits := fun op => (scan op 0 rs).take xs.length
  packMasks (bits (.shift 0)) (bits .ferment)

theorem readBack {xs : Bytes} (length : xs.length ≤ 32) (m : Layout) (op : Rewrite) :
    readMask (snapshot m xs) xs.length op = flags op 0 xs := by
  have h := captured (maskSize m (.shift 0) xs) (maskSize m .ferment xs) length op
  cases op with
  | ferment => exact h.trans (maskEq m .ferment xs (widthPos _))
  | shift p => exact h.trans ((maskEq m (.shift 0) xs (widthPos _)).trans (shiftEq p xs 0).symm)

theorem twoBits {xs : Bytes} (length : xs.length ≤ 31) (m : Layout) :
    (snapshot m xs).toNat < 2^62 := by
  have low := Wire.value_bound (mask m (.shift 0) 0 xs ++ mask m .ferment 0 xs)
  rw [List.length_append,maskSize,maskSize] at low
  have max := Nat.lt_of_lt_of_le low
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : xs.length+xs.length ≤ 62))
  change (UInt64.ofNat (Wire.value (mask m (.shift 0) 0 xs ++ mask m .ferment 0 xs))).toNat < _
  rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (Nat.lt_trans max (by decide : 2^62 < 2^64))]
  exact max

end Tile

end RCompress.Brotli.Segment
