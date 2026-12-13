import RCompress.Algorithms.RankLookup

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

structure Shared where
  letters : Array UInt8
  directory : Array Band

def number (d : Array Band) (absent : UInt8) (r : Reservoir) :=
  if r.size = 0 then absent else UInt8.ofNat (r.data + (get d r.size).bias.toNat)

def share (b : Book) : Shared :=
  let d := bands b
  ⟨(table b).map (number d (UInt8.ofNat (deep b.widths 1))),d⟩

def Shared.field (t : Shared) (i : Nat) : Reservoir :=
  match t.letters[i]? with
  | none => ⟨0,0⟩
  | some v =>
    let w := locate t.directory v.toNat 0 t.directory.size 4
    if w = 0 then ⟨0,0⟩
    else ⟨v.toNat-(get t.directory w).bias.toNat,w⟩

variable {b : Book} {i : Nat}

theorem extent (b : Book) : (table b).size = b.widths.length := by
  rw [table,compile,List.size_toArray,count]

theorem footprint (b : Book) : (share b).letters.size + 2*(share b).directory.size =
    b.widths.length + 2*b.depth := by simp [share,extent,bands]

theorem letter (ok : Rich b) (inside : i < b.widths.length) :
    (share b).letters[i]? = some (UInt8.ofNat (idOf b.widths i)) := by
  have available : i < (table b).size := by rwa [extent]
  have read : (table b)[i]? = some (lookup (table b) i) := by
    simp [lookup,Array.getElem?_eq_getElem available]
  rw [share,Array.getElem?_map,read,Option.map_some,number]
  have sz : (lookup (table b) i).size = width b.widths i := (Numerals.full b.ok i).2.1
  rw [sz,idOf]
  split
  · rfl
  next nonzero =>
    have live : 0 < width b.widths i := by omega
    have depth := (width_spec live).depth_le b.ok
    rw [info i live,get_eq live depth]
    have recoverable := recover ok inside live
    have le : (band b.widths (width b.widths i)).bias.toNat ≤ serial b.widths i := by
      rw [band,UInt8.toNat_ofNat']
      exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.sub_le ..) (interval inside).1)
    rw [← recoverable,Nat.sub_add_cancel le]

theorem absent (b : Book) (empty : width b.widths i = 0) :
    lookup (table b) i = ⟨0,0⟩ := by
  have bits : (lookup (table b) i).size = 0 := (Numerals.full b.ok i).2.1.trans empty
  have data : (lookup (table b) i).data = 0 := by
    have ok : (lookup (table b) i).Valid := (Numerals.full b.ok i).1
    rw [Reservoir.Valid,bits] at ok;omega
  exact (show Reservoir.mk _ _ = _ by rw [data,bits] : Reservoir.mk (lookup (table b) i).data
    (lookup (table b) i).size = Reservoir.mk 0 0)

theorem shared_eq (ok : Rich b) (i : Nat) :
    (share b).field i = lookup (table b) i := by
  rw [Shared.field]
  by_cases within : i < b.widths.length
  · have size : (share b).directory.size = b.depth := by simp [share,bands]
    have dec : (UInt8.ofNat (idOf b.widths i)).toNat = idOf b.widths i :=
      Nat.mod_eq_of_lt (idRange ok within)
    rw [letter ok within]
    dsimp only
    rw [dec,size]
    change (if locate (bands b) (idOf b.widths i) 0 b.depth 4 = 0 then _ else _) = _
    simp only [share,atMostFour ok within]
    split
    next zero => exact (absent b zero).symm
    next present =>
      have live : 0 < width b.widths i := by omega
      rw [get_eq live ((width_spec live).depth_le b.ok),info i live,
        idOf,ite_eq_right present,recover ok within live]
  · have out : (share b).letters.size ≤ i := by
      rw [share,Array.size_map,extent];omega
    rw [Array.getElem?_eq_none out]
    exact (absent b (by simp [width,List.getElem?_eq_none (Nat.le_of_not_lt within)])).symm

end RCompress.Zstd.Huffman.Fields
