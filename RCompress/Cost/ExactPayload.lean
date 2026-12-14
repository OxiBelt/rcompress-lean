import RCompress.Prefix.BandPeak
import RCompress.Prefix.BookKeys
import RCompress.Cost.SliceSize

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire Narrow

def allBytes (B : Nat) :=
  ((List.range 8).map fun j =>
    ((List.range (ceiling j-1)).map fun i =>
      (lineWidth B j (i+2) * span B j (i+2) + 7) / 8).sum).sum

variable {B w : Nat}

theorem bytes_eq (cap : Covers B w) : bytes (table (direct B w 8)) = allBytes B := by
  rw [direct_eq cap,bytes,allBytes]
  simp only [table,make,Array.toList_map,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j mem
  have early := List.mem_range.mp mem
  simp only [makeRow,List.toList_toArray,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i here
  have := List.mem_range.mp here
  rw [bandOf,Narrow.length,line_exact cap early (by omega) (by omega)]
  simp only [values,band,List.length_map,List.toList_toArray,List.length_range]

theorem packed_length (d : Directory) : (join (segments d)).length = bytes d := by
  rw [join,segments,bytes,List.length_flatMap,List.map_flatMap]
  simp only [Array.length_toList]
  generalize d.toList = xs
  induction xs <;> simp [*]

theorem strides (t : Table w) (le : w < 256) :
    ((segments (table t)).all fun s => s.stride < 256) = true := by
  rw [List.all_eq_true]
  intro s mem
  obtain ⟨line,hit,bandMem⟩ := List.mem_flatMap.mp mem
  rw [table,Array.toList_map] at hit
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hit
  rw [Array.toList_map] at bandMem
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp bandMem
  exact decide_eq_true (Nat.lt_of_le_of_lt (stride xs) le)

theorem allocated (cap : Covers B w) (small : w < 256) (fits : allBytes B < 65536) :
    ∃ t, prepare B w = some t ∧ t.directory.size = 1122 ∧ t.data.size = allBytes B := by
  let d := table (direct B w 8)
  have len : (join (segments d)).length = allBytes B := (packed_length d).trans (bytes_eq cap)
  have count : (segments d).length = 374 := by
    rw [show d = table (direct B w 8) by rfl,direct_eq cap]
    simp only [segments,List.length_flatMap,table,Array.toList_map,List.map_map,Function.comp_def,
      Array.length_toList,Array.size_map]
    exact Slice.entries ..
  refine ⟨⟨(addresses 0 (segments d)).toArray,(join (segments d)).toArray⟩,?_,?_,?_⟩
  · unfold prepare compact flatten
    exact ite_eq_left ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq len) fits,strides _ small⟩
  · simp only [List.size_toArray,length_addresses,count]
  · simp only [List.size_toArray,len]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem amounts : allBytes 254 = 55928 ∧ allBytes 127 = 19887 := by decide +kernel

theorem full_size :
    ∃ t, prepare 254 36 = some t ∧ t.directory.size = 1122 ∧ t.data.size = 55928 := by
  rw [← amounts.1]
  exact allocated covers_all (by decide) (by rw [amounts.1]; decide)

theorem direct_size :
    ∃ t, prepare 127 32 = some t ∧ t.directory.size = 1122 ∧ t.data.size = 19887 := by
  rw [← amounts.2]
  exact allocated covers_direct (by decide) (by rw [amounts.2]; decide)

end RCompress.PrefixCode.Threshold.Slice.Packed
