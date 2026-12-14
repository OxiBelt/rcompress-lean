import RCompress.Algorithms.FieldWindow

namespace RCompress.Wire.IndexBits
open Zstd.Huffman.Fields

def needed (k w : Nat) := (k%8+w+7)/8

def fetch (data : Array UInt8) (k w : Nat) :=
  let word := data.extract (k/8) (k/8 + needed k w)
  (value (unpack word.toList) / 2^(k%8)) % 2^w

variable {k w i : Nat}

theorem exact (data : Array UInt8) (room : k+w ≤ (unpack data.toList).length) :
    fetch data k w = value (((unpack data.toList).drop k).take w) := by
  let src := ((unpack data.toList).drop (8*(k/8))).take (8 * needed k w)
  have enough : k%8+w ≤ src.length := by
    simp only [src,needed,List.length_take,List.length_drop]
    omega
  have position : src.drop (k%8) =
      ((unpack data.toList).drop k).take (8 * needed k w-k%8) := by
    unfold src
    rw [List.drop_take,List.drop_drop,Nat.div_add_mod]
  rw [fetch,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left,
    takeBytes,dropBytes]
  change (value src / 2^(k%8)) % 2^w = _
  rw [(splitValue (bs := src) (i := k%8) (by omega)).1,
    (splitValue (bs := src.drop (k%8)) (i := w) (by rw [List.length_drop];omega)).2,
    position,List.take_take,Nat.min_eq_left (by unfold needed; omega)]

theorem six (cap : w ≤ 36) (k : Nat) : needed k w ≤ 6 := by
  unfold needed
  omega

theorem minimal {m : Nat} : needed k w ≤ m ↔ k%8 + w ≤ 8*m := by
  unfold needed
  omega

variable {pre post : Bits} {n : Nat}

theorem in_pack (fit : n < 2^w) :
    fetch (pack (pre ++ low w n ++ post)).toArray pre.length w = n := by
  have room : pre.length+w ≤
      (unpack (pack (pre ++ low w n ++ post)).toArray.toList).length := by
    rw [List.toList_toArray,unpack_pack,align]
    simp only [List.length_append,low_length]; omega
  rw [exact _ room,List.toList_toArray,unpack_pack,align,List.append_assoc,List.append_assoc,
    List.drop_left]
  have len := low_length w n
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),value_low fit]

end RCompress.Wire.IndexBits
