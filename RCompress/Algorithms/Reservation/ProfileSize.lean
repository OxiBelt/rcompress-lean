import RCompress.Algorithms.Reservation.CompletePolicies

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

variable {p : Budget} {s : Shape} {v i j : Nat}

theorem orderedParents (a : i ∈ cuts s v) (b : j ∈ cuts s v) (lt : i < j) :
    pivot s v i < pivot s v j := by
  have le := monotone s v (Nat.le_of_lt lt)
  have x := (selected.mp a).2
  have y := (selected.mp b).2
  apply Nat.lt_of_le_of_ne le
  intro eq
  rw [eq] at x
  omega

theorem sorted (ok : Applies p s) (v : Nat) :
    (frontier s v).Pairwise (fun xs ys => xs.sum < ys.sum ∧ loss p v ys < loss p v xs) := by
  rw [frontier]
  split
  · simp
  · rw [List.pairwise_map]
    have le : (cuts s v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply le.imp_of_mem
    intro i j ai bj lt
    have more := strict s (orderedParents ai bj lt)
    have left := score ok (selected.mp ai).1
    have right := score ok (selected.mp bj).1
    rw [(selected.mp ai).2] at left
    rw [(selected.mp bj).2] at right
    exact ⟨Nat.add_lt_add_left more _,by omega⟩

theorem distinct (ok : Applies p s) (v : Nat) : (frontier s v).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  apply (sorted ok v).imp
  intro a b lt eq
  subst b
  exact Nat.lt_irrefl _ lt.1

theorem size (s : Shape) (v : Nat) : (frontier s v).length ≤ max 1 (depth s v) := by
  rw [frontier]
  split
  · exact Nat.le_max_left 1 _
  · rw [List.length_map,cuts]
    exact Nat.le_trans (List.length_filter_le _ _)
      (by rw [List.length_range];omega)

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
