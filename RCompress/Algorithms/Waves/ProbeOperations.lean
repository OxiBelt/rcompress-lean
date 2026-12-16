import RCompress.Algorithms.Waves.ProbePopulations

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP

theorem length_bound {α β : Type} {f : α → List β} {xs : List α} {k : Nat}
    (fit : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp fit
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih rest) first

variable {n : Nat} (xs : List (Input n))

def candidates (xs : List (Input n)) (m : Nat) :=
  let keys := subset n m
  let cases := (pending xs keys).length
  let prev := fill xs m
  keys.flatMap fun j => (load prev (clear m j)).map (prepend cases j)

theorem length_cost (m : Nat) :
    (candidates xs m).length ≤ (subset n m).length*(subset n m).length := by
  apply length_bound
  intro j mem
  obtain ⟨less,remove⟩ := earlier mem
  rw [List.length_map,present_at xs less]
  have ok := cap (entry xs (clear m j))
  rw [remove,List.length_erase_of_mem mem] at ok
  have := List.length_pos_of_mem mem
  omega

theorem bounded_cost (m : Nat) :
    let row := candidates xs m
    (compare n).cost row+row.length ≤ (n*n)*(n*n) := by
  have le : (subset n m).length ≤ n := by
    simpa [subset,edges] using List.length_filter_le (bits n m) (edges n)
  have low := Nat.le_trans (length_cost xs m) (Nat.mul_le_mul le le)
  exact Nat.le_trans ((compare n).work _) (Nat.mul_le_mul low low)

def issue (xs : List (Input n)) (m : Nat) :=
  let row := candidates xs m
  (compare n).cost row+row.length

theorem total_bound (indices : List Nat) :
    (indices.map (issue xs)).sum ≤ indices.length*((n*n)*(n*n)) := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (bounded_cost xs i)

theorem all_cost :
    ((List.range (2^n)).map (issue xs)).sum ≤ 2^n*((n*n)*(n*n)) := by
  simpa using total_bound xs (List.range (2^n))

theorem realized (m : Nat) (nonempty : subset n m ≠ []) :
    compute xs m (fill xs m) = (compare n).prune (candidates xs m) := by
  rw [compute,ite_eq_right (fun h => nonempty (List.isEmpty_iff.mp h))]
  rfl

theorem saved (indices : List Nat) :
    (indices.map (fun i => (compute xs i (fill xs i)).length)).sum ≤
      moves (indices.map (subset n)) + indices.length := by
  induction indices with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    have one := cap (entry xs i)
    simp only [moves,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem memory :
    ((List.range (2^n)).map (fun i => (compute xs i (fill xs i)).length)).sum ≤
      n*2^n/2 + 2^n := by
  have total := saved xs (List.range (2^n))
  rw [List.length_range] at total
  rw [← direct_transitions]
  exact total

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
