import RCompress.Formats.Deflate.RevisedTree

namespace RCompress.Deflate.Variant.Donor
open PrefixCode RCompress.Deflate.Dynamic

theorem sparse {ls : List Nat} (deep : ∀ n ∈ ls, n = 0 ∨ 9 ≤ n) :
    (ls.map (scaledUnit 15)).sum ≤ 64*ls.length := by
  induction ls with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp deep
    specialize ih tail
    have small : scaledUnit 15 x ≤ 64 := by
      unfold scaledUnit
      split
      · decide
      · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 15-x ≤ 6 by omega)
    rw [List.map_cons,List.sum_cons,List.length_cons];omega

variable {b : Books}

theorem shallow (base : Base b) : ∃ i, i < 285 ∧ 0 < width b.literals i ∧ width b.literals i ≤ 8 := by
  apply Classical.byContradiction
  intro no
  have deep : ∀ n ∈ source b, n = 0 ∨ 9 ≤ n := by
    intro n mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < 285 := by rw [← size base];exact (List.getElem?_eq_some_iff.mp hit).choose
    have found : width b.literals i = n := by
      rw [← at_old b lt,width,hit];rfl
    by_cases zero : n = 0
    · exact Or.inl zero
    · right
      apply Nat.le_of_not_gt
      intro short
      exact no ⟨_,lt,by omega,by omega⟩
  have impossible := sparse deep
  rw [mass_sum (small b),budget base,size base] at impossible
  omega

theorem always (base : Base b) : ∃ x, Can b x ∧ x.split = true ∧ allotted b x ≤ 9 := by
  obtain ⟨i,lt,pos,le⟩ := shallow base
  refine ⟨⟨i,true⟩,⟨lt,pos,?_,fun _ => rfl⟩,rfl,?_⟩ <;>
    change width b.literals i+1 ≤ _ <;> omega

end RCompress.Deflate.Variant.Donor
