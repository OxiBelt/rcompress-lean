import RCompress.Algorithms.RankTable

namespace RCompress.Zstd.Huffman.Fields
open Wire Forward PrefixCode Numerals

def word (data : Array UInt8) (k : Nat) :=
  let read := fun i => (data[i]?.getD 0).toNat
  read k + 256 * (read (k+1) + 256 * read (k+2))

theorem value3 (xs : Bytes) :
    value (unpack (xs.take 3)) =
    (xs[0]?.getD 0).toNat + 256*((xs[1]?.getD 0).toNat + 256*(xs[2]?.getD 0).toNat) := by
  rcases xs with _ | ⟨a,_|⟨b,_|⟨c,xs⟩⟩⟩ <;>
    simp [unpack_cons,value_append,show value [] = 0 by rfl]

theorem window (data : Array UInt8) (k : Nat) :
    word data k = value (unpack ((data.toList.drop k).take 3)) := by
  rw [value3]
  simp only [List.getElem?_drop,Array.getElem?_toList,Nat.add_zero];rfl

theorem takeBytes (xs : Bytes) (n : Nat) :
    unpack (xs.take n) = (unpack xs).take (8*n) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.take_succ_cons,unpack_cons,ih,unpack_cons,List.take_append,octet_length,
        Nat.mul_succ,Nat.add_sub_cancel]
      rw [List.take_of_length_le (l := octet x) (by rw [octet_length];omega)]

theorem dropBytes (xs : Bytes) (n : Nat) :
    unpack (xs.drop n) = (unpack xs).drop (8*n) := by
  apply List.append_cancel_left (as := unpack (xs.take n))
  rw [← unpack_append,List.take_append_drop,takeBytes,List.take_append_drop]

theorem splitValue {bs : Bits} {i : Nat} (inside : i ≤ bs.length) :
    value bs / 2^i = value (bs.drop i) ∧ value bs % 2^i = value (bs.take i) := by
  have eq : value bs = value (bs.take i) + 2^i * value (bs.drop i) := by
    have eq := value_append (bs.take i) (bs.drop i)
    rw [List.take_append_drop,List.length_take_of_le inside] at eq;exact eq
  have small := value_bound (bs.take i)
  rw [List.length_take_of_le inside] at small
  rw [eq,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt small,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact ⟨rfl,rfl⟩

def half (data : Array UInt8) (k : Nat) :=
  (data[k]?.getD 0).toNat + 256*(data[k+1]?.getD 0).toNat

theorem half_word (data : Array UInt8) (k : Nat) :
    word data k % 2^16 = half data k := by
  have := (data[k]?.getD 0).toNat_lt
  have := (data[k+1]?.getD 0).toNat_lt
  simp only [word,half]
  omega

def slice (data : Array UInt8) (k w : Nat) :=
  let x := if k%8 + w ≤ 16 then half data (k/8) else word data (k/8)
  (x / 2^(k%8)) % 2^w

theorem slice_word (data : Array UInt8) (k w : Nat) :
    slice data k w = (word data (k/8) / 2^(k%8)) % 2^w := by
  rw [slice]
  split
  next short =>
    rw [← half_word,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← Nat.pow_add,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 short)]
  next => rfl

theorem slice_eq (data : Array UInt8) {k w : Nat} (cap : w ≤ 11)
    (room : k+w ≤ (unpack data.toList).length) :
    slice data k w = value (((unpack data.toList).drop k).take w) := by
  let src := ((unpack data.toList).drop (8*(k/8))).take 24
  have enough : k%8+w ≤ src.length := by
    unfold src;rw [List.length_take,List.length_drop];omega
  have position : src.drop (k%8) = ((unpack data.toList).drop k).take (24-k%8) := by
    unfold src;rw [List.drop_take,List.drop_drop,Nat.div_add_mod]
  rw [slice_word,window,takeBytes,dropBytes]
  change (value src / 2^(k%8)) % 2^w = _
  rw [(splitValue (bs := src) (i := k%8) (by omega)).1,
    (splitValue (bs := src.drop (k%8)) (i := w) (by rw [List.length_drop];omega)).2,
    position,List.take_take,Nat.min_eq_left (by omega)]

variable {α : Type}

def slab (w : Nat) (get : α → Nat) (xs : List α) := xs.flatMap fun r => low w (get r)

theorem slab_size (w : Nat) (get : α → Nat) (xs : List α) :
    (slab w get xs).length = w*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold slab at *
    rw [List.flatMap_cons,List.length_append,low_length,ih,List.length_cons,Nat.mul_succ];omega

theorem readSlab (xs : List α) {w i : Nat} (get : α → Nat) (cap : w ≤ 11) (live : i < xs.length)
    (fit : get xs[i] < 2^w) :
    slice (pack (slab w get xs)).toArray (w*i) w = get xs[i] := by
  have bound : w*i+w ≤ (unpack (pack (slab w get xs)).toArray.toList).length := by
    rw [List.toList_toArray,unpack_pack,align,List.length_append,slab_size,← Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left w live) (Nat.le_add_right ..)
  have split : slab w get xs = slab w get (xs.take i) ++
      (low w (get xs[i]) ++ slab w get (xs.drop (i+1))) := by
    conv => lhs;arg 3;rw [← List.take_append_drop i xs,List.drop_eq_getElem_cons live]
    rw [slab,List.flatMap_append,List.flatMap_cons];rfl
  have head : (slab w get (xs.take i)).length = w*i := by
    rw [slab_size,List.length_take_of_le (Nat.le_of_lt live)]
  have extract {bs a r : Bits} {k : Nat} (sz : bs.length = k) (len : a.length = w) :
      (((bs ++ (a ++ r)).drop k).take w) = a := by
    rw [← sz,List.drop_left,← len,List.take_left]
  rw [slice_eq _ cap bound,List.toList_toArray,unpack_pack,align,split,
    List.append_assoc,List.append_assoc,extract head (low_length ..),value_low fit]

def raw := slab 11 rank
def load (data : Array UInt8) (offset : Nat) := slice data offset 11

theorem raw_size (xs : List Reservoir) : (raw xs).length = 11*xs.length := slab_size ..

theorem readRank (xs : List Reservoir) {i : Nat} (live : i < xs.length)
    (fit : FitsSlot xs[i]) : load (pack (raw xs)).toArray (11*i) = rank xs[i] :=
  readSlab xs rank (Nat.le_refl _) live (by have := (forward fit).1;omega)

end RCompress.Zstd.Huffman.Fields
