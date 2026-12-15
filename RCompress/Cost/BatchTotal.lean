import RCompress.Cost.ArithmeticProfile

namespace RCompress.Deflate.Describe.Finite.All
open Joint RCompress.Deflate.Dynamic

theorem visits (bs : List Batch) (r : Nat) : (asked bs r).length ≤ 512 := by
  apply Nat.le_trans (List.length_filter_le ..)
  exact Nat.le_of_eq head_count

theorem row_cost (bs : List Batch) (r : Nat) :
    ((asked bs r).map (costAt bs r)).sum ≤ 512*weight (group bs 0) := by
  have limit := map_total (costAt bs r) (asked bs r) (weight (group bs 0))
    (fun _ _ => bounded ..)
  apply Nat.le_trans limit
  rw [Nat.mul_comm 512]
  exact Nat.mul_le_mul_left _ (visits ..)

theorem bound (bs : List Batch) :
    charges bs ≤ 64*(positive bs).length + 4096*weight (group bs 0) := by
  apply Nat.add_le_add_left
  have limit := map_total (fun r => ((asked bs r).map (costAt bs r)).sum)
    (List.range 8) (512*weight (group bs 0)) (fun r _ => row_cost bs r)
  rw [List.length_range] at limit
  unfold inspected
  omega

theorem positive_weight {b : Books} (ok : Legal .complete b.literals b.distances) :
    0 < weight (positive (batches (input b))) := by
  have present := PrefixCode.width_spec ok.1
  have hit : PrefixCode.width b.literals 256 ∈ input b :=
    List.mem_append_left _ (List.mem_of_getElem? present.1)
  rw [← decode_batches (input b)] at hit
  obtain ⟨v,mem,eq⟩ := List.mem_flatMap.mp hit
  have active := List.eq_of_mem_replicate eq
  have pos : 0 < v.value := active ▸ ok.1
  have used : v ∈ positive (batches (input b)) :=
    List.mem_filter.mpr ⟨mem,by simp [Nat.ne_of_gt pos]⟩
  exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (List.ne_nil_of_mem used)) (size_le _)

theorem ceiling {b : Books} (count : CountsOK b) (ok : Legal .complete b.literals b.distances) :
    charges (batches (input b)) ≤ 1298496 := by
  have limit := bound (batches (input b))
  have size := size_le (positive (batches (input b)))
  have widths := split_cost (batches (input b))
  have len : weight (batches (input b)) ≤ 318 :=
    Nat.le_trans (Nat.le_of_eq (batch_size _)) (total_widths count)
  have somePositive := positive_weight ok
  omega

end RCompress.Deflate.Describe.Finite.All
