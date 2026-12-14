import RCompress.Core.IndexBits

namespace RCompress.Wire.Narrow
open Zstd.Huffman.Fields

def space (x : Nat) := if x = 0 then 0 else x.log2+1

def width : List Nat → Nat
  | [] => 0
  | x :: xs => max (space x) (width xs)

variable {n w i : Nat} {xs : List Nat}

theorem space_iff : space n ≤ w ↔ n < 2^w := by
  rw [space]
  split
  next eq => subst n; exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos _)
  next ne => exact Nat.log2_lt ne

theorem minimum : width xs ≤ w ↔ ∀ x ∈ xs, x < 2^w := by
  induction xs with
  | nil => simp [width]
  | cons x xs ih =>
    rw [width,Nat.max_le,space_iff,ih,List.forall_mem_cons]

theorem fits (mem : n ∈ xs) : n < 2^width xs :=
  (minimum.mp (Nat.le_refl _)) _ mem

structure Segment where
  stride : Nat
  bytes : Array UInt8

def compress (xs : List Nat) : Segment :=
  ⟨width xs,(pack (slab (width xs) id xs)).toArray⟩

def Segment.get (s : Segment) (i : Nat) :=
  IndexBits.fetch s.bytes (s.stride*i) s.stride

theorem length (xs : List Nat) :
    (compress xs).bytes.size = (width xs*xs.length+7)/8 := by
  simp only [compress,List.size_toArray,pack_length,slab_size]

theorem at_index (live : i < xs.length) : (compress xs).get i = xs[i] := by
  let a := slab (width xs) id (xs.take i)
  let b := slab (width xs) id (xs.drop (i+1))
  have split : slab (width xs) id xs = a ++ low (width xs) xs[i] ++ b := by
    conv => lhs;arg 3;rw [← List.take_append_drop i xs,List.drop_eq_getElem_cons live]
    rw [slab,List.flatMap_append,List.flatMap_cons,List.append_assoc]
    rfl
  have sz : a.length = width xs * i := by
    unfold a
    rw [slab_size,List.length_take_of_le (Nat.le_of_lt live)]
  rw [compress,Segment.get]
  simp only [split,← sz]
  exact IndexBits.in_pack (fits (List.getElem_mem ..))

end RCompress.Wire.Narrow
