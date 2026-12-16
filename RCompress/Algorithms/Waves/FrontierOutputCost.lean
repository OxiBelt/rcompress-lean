import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.LZ.Wave.Preference

variable {α : Type} (g : Preference α)

theorem growth (x : α) (xs : List α) (more : xs.length < (g.put x xs).length) :
    g.comparisons x xs = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [put,List.length_cons] at more
    rw [comparisons,List.length_cons]
    split
    next yes => rw [ite_eq_left yes,List.length_cons] at more;omega
    next no =>
      rw [ite_eq_right no] at more
      split at more
      · have := g.length_put x ys;omega
      · rw [List.length_cons] at more
        have := ih (by omega)
        omega

theorem output_cost (xs : List α) :
    let n := (g.prune xs).length
    n*(n-1) ≤ g.cost xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (g.put x (g.prune xs)).length * ((g.put x (g.prune xs)).length-1) ≤ _
    rw [cost]
    dsimp only at ih
    by_cases more : (g.prune xs).length < (g.put x (g.prune xs)).length
    · have eq := Nat.le_antisymm (g.length_put x _) more
      rw [eq,g.growth _ _ more,Nat.add_sub_cancel,Nat.succ_mul]
      generalize (g.prune xs).length = n at *
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel] at ih
        rw [Nat.mul_succ]
        omega
    · exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_not_gt more) (Nat.sub_le_sub_right
        (Nat.le_of_not_gt more) 1)) (Nat.le_trans ih (Nat.le_add_left _ _))

end RCompress.LZ.Wave.Preference
