import RCompress.Cost.SparseIDs

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

/-- A width followed by a last-index byte, a packed identifier array
    and two directory bytes per code length. -/
structure Dense where
  stride : UInt8
  last : UInt8
  ids : Array UInt8
  directory : Array Band

def dense (b : Book) : Dense :=
  let n := bits (distinct b.widths)
  let t := share b
  ⟨UInt8.ofNat n,UInt8.ofNat (b.widths.length-1),
    (pack (slab n UInt8.toNat t.letters.toList)).toArray,t.directory⟩

def Dense.size (t : Dense) := 2 + t.ids.size + 2*t.directory.size

def Dense.field (t : Dense) (i : Nat) : Reservoir :=
  if i ≤ t.last.toNat then
    let w := t.stride.toNat
    let v := slice t.ids (w*i) w
    let k := locate t.directory v 0 t.directory.size 4
    if k = 0 then ⟨0,0⟩ else ⟨v-(get t.directory k).bias.toNat,k⟩
  else ⟨0,0⟩

variable {b : Book} {i : Nat}

theorem dense_size (b : Book) :
    (dense b).size = 2 + (bits (distinct b.widths)*b.widths.length+7)/8 + 2*b.depth := by
  simp only [Dense.size,dense,List.size_toArray,pack_length,slab_size,Array.length_toList,
    share,Array.size_map,extent,bands,List.length_map,List.length_range]

theorem packed_id (ok : Rich b) (live : i < b.widths.length) :
    let w := bits (distinct b.widths)
    slice (dense b).ids (w*i) w = idOf b.widths i := by
  have size : i < (share b).letters.toList.length := by
    simpa [share,extent]
  have symbol := (List.getElem?_eq_some_iff.mp
    (show (share b).letters.toList[i]? = _ from (Array.getElem?_toList ..).trans (letter ok live))).choose_spec
  have code : (share b).letters.toList[i].toNat = idOf b.widths i := by
    rw [symbol,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (idRange ok live)]
  have fit : (share b).letters.toList[i].toNat < 2^bits (distinct b.widths) := by
    rw [code]
    exact Nat.lt_of_lt_of_le (fitsID live) ((fits_iff ..).mp (Nat.le_refl _))
  exact (readSlab _ UInt8.toNat (Nat.le_trans (maxBits ok) (by decide)) size fit).trans code

theorem dense_eq (ok : Rich b) (i : Nat) : (dense b).field i = lookup (table b) i := by
  have depth := maxBits ok
  have len := ok.1.2.1
  have peak := List.length_pos_iff.mpr (List.ne_nil_of_mem ok.2)
  have last : (dense b).last.toNat = b.widths.length-1 := Nat.mod_eq_of_lt (by omega)
  have stride : (dense b).stride.toNat = bits (distinct b.widths) := Nat.mod_eq_of_lt (by omega)
  rw [Dense.field,last]
  split
  next within =>
    have inside : i < b.widths.length := by omega
    rw [← shared_eq ok i,Shared.field,letter ok inside]
    dsimp only
    rw [stride,packed_id ok inside,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (idRange ok inside)]
    rfl
  next => exact (absent b (by simp [width,List.getElem?_eq_none (by omega : b.widths.length ≤ i)])).symm

end RCompress.Zstd.Huffman.Fields
