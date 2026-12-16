import RCompress.Formats.Brotli.Scalars.TileReduction

namespace RCompress.Brotli.Scalars

namespace Mask

def balanced (xs : List Mask) : Tree :=
  if xs.length < 2 then
    match xs with
    | [] => .empty
    | a::_ => .leaf a
  else
    let m := xs.length/2
    .pair (balanced (xs.take m)) (balanced (xs.drop m))
termination_by xs.length
decreasing_by
  · rw [List.length_take];omega
  · rw [List.length_drop];omega

theorem plan (xs : List Mask) :
    (balanced xs).leaves = xs ∧ (balanced xs).work = xs.length-1 := by
  rw [balanced.eq_def xs]
  split
  next h =>
    rcases xs with _|⟨a,_|⟨b,bs⟩⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · simp at h;omega
  next h =>
    obtain ⟨a,n⟩ := plan (xs.take (xs.length/2))
    obtain ⟨b,m⟩ := plan (xs.drop (xs.length/2))
    rw [Tree.leaves,a,b,List.take_append_drop,Tree.work,n,m,List.length_take,List.length_drop]
    exact ⟨rfl,by omega⟩
termination_by xs.length
decreasing_by
  · rw [List.length_take];omega
  · rw [List.length_drop];omega

theorem depthCap (k : Nat) (xs : List Mask) (fit : xs.length ≤ 2^k) :
    (balanced xs).depth ≤ k := by
  induction k generalizing xs with
  | zero =>
    rw [balanced.eq_def xs,ite_eq_left (show xs.length < 2 by simp only [Nat.pow_zero] at fit;omega)]
    cases xs <;> exact Nat.le_refl _
  | succ k ih =>
    rw [balanced.eq_def xs]
    split
    · cases xs <;> exact Nat.zero_le _
    · rw [Nat.pow_succ] at fit
      have l := ih (xs.take (xs.length/2)) (by rw [List.length_take];omega)
      have r := ih (xs.drop (xs.length/2)) (by rw [List.length_drop];omega)
      rw [Tree.depth];omega

theorem binary (xs : List Mask) : (balanced xs).execute = combine xs := by
  rw [Tree.spec,(plan xs).1]

theorem best (t : Tree) (xs : List Mask) (perm : t.leaves.Perm xs) :
    (balanced xs).work ≤ t.work ∧ (balanced xs).depth ≤ t.depth := by
  have h := t.covers
  rw [perm.length_eq] at h
  exact ⟨by rw [(plan xs).2];omega, depthCap _ _ h.2⟩

end Mask

end RCompress.Brotli.Scalars
