import RCompress.Formats.Zstd.Huffman.Reduction.BinaryMinimum

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def ways (n : Nat) := if n ≤ 10 then n+1 else 10

theorem tailSize (n : Nat) : (tails n).length = ways n := by
  rw [tails,List.filter_map,List.length_map]
  simp only [Function.comp_def]
  by_cases small : n ≤ 10
  · rw [Nat.min_eq_left small,ways,ite_eq_left small]
    have h : ∀ i ∈ List.range (n+1), (choose n i).length ≤ 10 := by
      intro i hi
      have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
      rw [(solution le).2.2]
      split <;> omega
    rw [List.filter_eq_self.mpr (fun i e => decide_eq_true (h i e)),List.length_range]
  rw [Nat.min_eq_right (by omega),List.range_succ,List.filter_append]
  have h : ∀ i ∈ List.range 10, (choose n i).length ≤ 10 := by
    intro i hi
    have := List.mem_range.mp hi
    rw [(solution (show i ≤ n by omega)).2.2]
    split <;> omega
  rw [List.filter_eq_self.mpr (fun i e => decide_eq_true (h i e)),List.length_append,
    List.length_range,List.filter_cons]
  have len := (solution (show 10 ≤ n by omega)).2.2
  simp [len,ways,small,show n ≠ 10 by omega]

def cardinality (d : Nat) :=
  ((values (2^d)).map (fun x =>
    ((values (2^d-x.natAbs)).map (fun y =>
      if y = 0 then 0 else ways (room (2^d) x y))).sum)).sum

theorem logSize (d : Nat) : (atLog d).length = cardinality d := by
  rw [atLog,List.length_flatMap,cardinality]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro y _
  split <;> simp [tailSize]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem total : reduced.length = 23821 := by
  rw [reduced,List.length_cons,List.length_append,logSize,logSize]
  decide +kernel

end RCompress.Zstd.Huffman.Reduction
