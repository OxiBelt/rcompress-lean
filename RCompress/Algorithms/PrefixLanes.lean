import RCompress.Core.EqualPhase
import RCompress.Algorithms.FieldWindow

namespace RCompress.Wire.FirstPad
open Zstd.Huffman.Fields

theorem zero_value (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,ih]

theorem at_byte {xs : Bytes} {i : Nat} (lt : i < xs.length) :
    xs[i].toNat = value (((unpack xs).drop (8*i)).take 8) := by
  have eq : ((xs.drop i).take 1) = [xs[i]] := by rw [List.drop_eq_getElem_cons lt]; rfl
  have val := congrArg (fun ys => value (unpack ys)) eq
  rw [takeBytes,dropBytes,Nat.mul_one] at val
  simpa [unpack_cons] using val.symm

theorem packed_byte {bs : Bits} {i : Nat} (lt : i < (pack bs).length) :
    (pack bs)[i].toNat = value ((bs.drop (8*i)).take 8) := by
  have enough : 8*i ≤ bs.length := by rw [pack_length] at lt; omega
  rw [at_byte lt,unpack_pack,align,List.drop_append_of_le_length enough,List.take_append,
    value_append,List.take_replicate,zero_value,Nat.mul_zero,Nat.add_zero]

def payload (data : Array UInt8) (old n : Nat) :=
  ((unpack data.toList).drop old).take n

/-- Two guarded source bytes suffice even for the most unaligned
    eight-bit fragment. Empty fragments read nothing. -/
def fragment (data : Array UInt8) (k w : Nat) :=
  if w = 0 then 0 else (half data (k/8) / 2^(k%8)) % 2^w

def lane (data : Array UInt8) (old n : Nat) (fresh : Bits) (i : Nat) :=
  let base := 8*i
  let header := (fresh.drop base).take 8
  let j := base-fresh.length
  let width := min (n-j) (8-header.length)
  let x := fragment data (old+j) width
  UInt8.ofNat (value header + 2^header.length*x)

variable {data : Array UInt8} {old n : Nat}

theorem fragment_eq (fits : old+n ≤ 8*data.size) (j w : Nat) (cap : w ≤ 8) :
    fragment data (old+j) (min (n-j) w) =
      value (((payload data old n).drop j).take w) := by
  rw [payload,List.drop_take,List.drop_drop,List.take_take,Nat.min_comm w]
  rw [fragment]
  split
  next zero => rw [zero]; rfl
  next pos =>
    have room : old+j+min (n-j) w ≤ (unpack data.toList).length := by
      rw [unpack_length,Array.length_toList]; omega
    rw [← slice_eq data (by omega) room,slice,ite_eq_left (by omega)]

theorem lane_eq (fits : old+n ≤ 8*data.size) (fresh : Bits) {i : Nat}
    (lt : i < (pack (fresh++payload data old n)).length) :
    lane data old n fresh i = (pack (fresh++payload data old n))[i] := by
  refine Eq.trans ?_ (show UInt8.ofNat (pack (fresh++payload data old n))[i].toNat = _ from
    UInt8.ofNat_toNat)
  rw [packed_byte lt]
  rw [lane]
  rw [fragment_eq fits _ _ (by omega),List.drop_append,List.take_append,value_append,
    List.length_take]
  rw [show 8-min 8 (fresh.drop (8*i)).length = 8-(fresh.drop (8*i)).length by omega]

end RCompress.Wire.FirstPad
