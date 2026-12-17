import RCompress.Formats.Shared.Search.ResidueDirectory

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

open Std

def slots (n : Nat) := if n = 0 then 0 else 1+min n 128+n+n

def smallKeys (rs : List Row) :=
  if rs.length < 128 then
    rs.map fun r => (Mask.low7 ⟨r.1.val%128,Nat.mod_lt _ (by decide)⟩).pack
  else (List.finRange 128).map (fun k => (Mask.low7 k).pack)

def possibleKeys (rs : List Row) :=
  Mask.any.pack :: (smallKeys rs ++
    (rs.map fun r => (Mask.low11 ⟨r.1.val%2048,Nat.mod_lt _ (by decide)⟩).pack) ++
    (rs.map fun r => (Mask.only r.1).pack))

theorem keyRange (rs : List Row) : HashMap.keys (ranks rs) ⊆ possibleKeys rs := by
  intro i h
  have e := Mask.decodeEncode i
  rw [← e] at h ⊢
  obtain ⟨r,mem,ok⟩ := (admitted ..).mp h
  have member := (selector_iff ..).mpr ok
  simp only [selectors,List.mem_cons,List.not_mem_nil,or_false] at member
  simp only [possibleKeys,List.mem_cons,List.mem_append]
  rcases member with a|b|c|d
  · exact .inl (congrArg Mask.pack a)
  · rw [b]
    refine .inr (.inl (.inl ?_))
    unfold smallKeys;split
    · exact List.mem_map.mpr ⟨_,mem,rfl⟩
    · exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
  · rw [c]
    exact .inr (.inl (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩)))
  · rw [d]
    exact .inr (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩))

theorem keyBound (rs : List Row) : (ranks rs).size ≤ slots rs.length := by
  by_cases h : rs.length = 0
  · have low := totalCells rs
    simp [h] at low
    simp [h,low,slots]
  rw [← HashMap.length_keys]
  apply Nat.le_trans (HashMap.nodup_keys.length_le_of_subset (keyRange rs))
  simp only [possibleKeys,List.length_cons,List.length_append,List.length_map,smallKeys,slots,
    ite_eq_right h]
  split <;> simp <;> omega

def consecutive (n : Nat) : List Row := (List.range n).map fun j =>
  (⟨j%65536,Nat.mod_lt _ (by decide)⟩,j)

def label (n : Fin 256) (i : Fin (slots n.val)) : Mask :=
  if i.val = 0 then .any
  else if h : i.val ≤ min n.val 128 then .low7 ⟨i.val-1,by omega⟩
  else if h : i.val ≤ min n.val 128+n.val then .low11 ⟨i.val-1-min n.val 128,by omega⟩
  else .only ⟨i.val-1-min n.val 128-n.val,by
    have le := i.isLt
    unfold slots at le
    split at le <;> omega⟩

theorem labelInjective (n : Fin 256) :
    Function.Injective (fun i => (label n i).pack) := by
  intro i j e
  have eq := congrArg Mask.unpack e
  simp only [Mask.encodeDecode,label] at eq
  apply Fin.ext
  repeat' first | contradiction | (split at eq) | (injection eq with eq) | omega

theorem labelKey (n : Fin 256) (i : Fin (slots n.val)) :
    (label n i).pack ∈ HashMap.keys (ranks (consecutive n.val)) := by
  let m := label n i
  have low : m ≠ .reject ∧ m.key < n.val := by
    have hi := i.isLt
    unfold slots at hi
    unfold m label
    split at hi
    · omega
    repeat' first | split | (simp only [Mask.key,ne_eq,reduceCtorEq,not_false_eq_true,true_and];omega)
  apply (admitted ..).mpr
  refine ⟨(m.first,m.key),List.mem_map.mpr ⟨m.key,List.mem_range.mpr low.2,?_⟩,
    Mask.accepts low.1⟩
  simp [Mask.first,Nat.mod_eq_of_lt (Mask.representable m)]

theorem sharp (n : Fin 256) :
    (ranks (consecutive n.val)).size = slots n.val := by
  refine Nat.le_antisymm (by simpa [consecutive] using keyBound (consecutive n.val)) ?_
  let labels := (List.finRange (slots n.val)).map (fun i => (label n i).pack)
  have unique : labels.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun ne eq => ne (labelInjective n eq)))
  have subset : labels ⊆ HashMap.keys (ranks (consecutive n.val)) := by
    intro k h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact labelKey ..
  simpa [labels] using unique.length_le_of_subset subset

theorem maximum {rs : List Row} (limit : rs.length ≤ 255) :
    (ranks rs).size ≤ 639 ∧ (ranks (consecutive 255)).size = 639 := by
  refine ⟨Nat.le_trans (keyBound rs) ?_,sharp 255⟩
  unfold slots;split <;> omega

end RCompress.Shared.Search
