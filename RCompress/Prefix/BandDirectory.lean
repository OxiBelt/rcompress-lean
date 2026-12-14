import RCompress.Core.ByteDirectory
import RCompress.Prefix.NarrowPrice

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire Narrow

def segments (d : Directory) := d.toList.flatMap Array.toList

def atLevel (j : Nat) := 2^(j+1)-2-j

theorem first_band {j : Nat} (early : j ≤ 7) :
    ((List.range j).map (fun k => ceiling k-1)).sum = atLevel j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) early
    have : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    rw [List.range_succ,List.map_append,List.sum_append,ih (by omega)]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ceiling,
      atLevel,Nat.pow_succ _ (j+1),Nat.pow_succ _ j] at *
    omega

theorem segment_index {j i : Nat} {row : Array Segment} {s : Segment} {d : Directory}
    (rowAt : d[j]? = some row) (item : row[i]? = some s)
    (cost : (segments (d.extract 0 j)).length = atLevel j) :
    (segments d)[atLevel j+i]? = some s := by
  obtain ⟨live,eq⟩ := List.getElem?_eq_some_iff.mp
    (show d.toList[j]? = some row by rw [Array.getElem?_toList,rowAt])
  have pre : segments (d.extract 0 j) = (d.toList.take j).flatMap Array.toList := by
    simp [segments,Array.toList_extract,List.extract_eq_take_drop]
  rw [pre] at cost
  rw [segments]
  conv => lhs; arg 1; arg 2; rw [← List.take_append_drop j d.toList,
    List.drop_eq_getElem_cons live,eq]
  rw [List.flatMap_append,List.getElem?_append_right (by omega),cost,Nat.add_sub_cancel_left,
    List.flatMap_cons,List.getElem?_append_left (by
      have := (Array.getElem?_eq_some_iff.mp item).1
      simpa)]
  rwa [Array.getElem?_toList]

end RCompress.PrefixCode.Threshold.Slice.Packed
