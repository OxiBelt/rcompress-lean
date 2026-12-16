import RCompress.Formats.Brotli.Scalars.ParallelConstraints

namespace RCompress.Brotli.Scalars

namespace Mask

def tree (every : Bool) (xs ys : Bytes) :=
  balanced (constraints every (groups xs) (groups ys))

theorem parallel (every : Bool) (xs ys : Bytes) :
    (tree every xs ys).execute = scan every any xs ys := by
  rw [tree,binary]
  apply ext
  intro p
  exact (matchesWire p every xs ys).trans (scanExact p every xs ys).symm

theorem fieldCount (every : Bool) (xs ys : List Bytes) :
    (constraints every xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl _
    | cons => simp [constraints]
  | cons x xs ih =>
    cases ys with
    | nil => simp [constraints]
    | cons y ys =>
      have lim := ih ys
      rw [constraints,List.length_cons,List.length_cons,List.length_cons]
      cases every with
      | true => simp;omega
      | false =>
        by_cases eq : xs = ys
        · simp [eq]
        · have pos : 0 < xs.length ∨ 0 < ys.length := by
            by_cases empty : xs = []
            · subst xs;right;exact List.length_pos_iff.mpr (Ne.symm eq)
            · exact .inl (List.length_pos_iff.mpr empty)
          simp [eq];omega

theorem itFits {xs ys : Bytes} (x : xs.length ≤ 31) (y : ys.length ≤ 31)
    (every : Bool) :
    (tree every xs ys).work ≤ 30 ∧ (tree every xs ys).depth ≤ 5 := by
  have h := fieldCount every (groups xs) (groups ys)
  have := (count xs).1
  have := (count ys).1
  rw [tree,(plan _).2]
  exact ⟨by omega,depthCap 5 _ (by omega)⟩

theorem saturated :
    let data : Bytes := List.replicate 31 97
    (tree true data data).work = 30 ∧ (tree true data data).depth = 5 := by
  decide +kernel

end Mask

end RCompress.Brotli.Scalars
