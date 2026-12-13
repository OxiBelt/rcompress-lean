import RCompress.Experiments.PrefixPeak

namespace RCompress.Brotli.Run.Extreme
open Wire Aux

/-- A whole repeat chain from the start of its tag's accumulation.
    The prefix fixes the anchor. The suffix is unrestricted. -/
def Contains (ops : List Op) (w k : Nat) :=
  ∃ before ds after pre r n, ops = before ++ (chain w ds ++ after) ∧
    Expands {} before pre r ∧ w ≤ 15 ∧ r.tag ≠ tag w ∧ (w ≠ 0 → r.nonzero = w) ∧
    Digits (radix (tag w)) ds n ∧ k ≤ ds.length

variable {r s t : Repetition} {ops ps : List Op} {xs ys : List Nat} {w k : Nat}

theorem anchorSource (valid : Expands r ops xs s) :
    s.nonzero = r.nonzero ∨ s.nonzero ∈ xs := by
  induction valid with
  | nil => exact Or.inl rfl
  | @cons r t a ops xs _ _ _ ih =>
    rcases ih with same | mem
    · rw [same];simp only [Op.effect,extend];split
      next direct =>
        dsimp only;split
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ (List.mem_replicate.mpr ⟨by decide,rfl⟩))
      next => exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ mem)

theorem consume (left : Expands r ps xs s) (complete : Expands r (ps++ops) ys t) :
    ∃ rest, ys = xs ++ rest ∧ Expands s ops rest t := by
  induction left generalizing ys with
  | nil => exact ⟨_,rfl,complete⟩
  | cons _ _ _ ih =>
    rw [List.cons_append] at complete
    cases complete with
    | cons _ _ tail =>
      obtain ⟨rest,rfl,spec⟩ := ih tail
      exact ⟨_,(List.append_assoc ..).symm,spec⟩

theorem counted (found : Contains ops w (k+1)) (all : Expands {} ops xs t) :
    w ≤ 15 ∧ capacity (radix (tag w)) k + 1 + (if w = 0 ∨ w = 8 then 0 else 1) ≤
      xs.count w := by
  obtain ⟨_,ds,_,pre,r,n,rfl,first,small,old,anchor,digits,depth⟩ := found
  obtain ⟨_,rfl,more⟩ := consume first all
  obtain ⟨_,rfl,_⟩ := consume (chain_ok small old anchor digits) more
  have big : capacity (radix (tag w)) k < n := by
    apply Nat.lt_of_not_ge
    intro le
    have low := few (radix_ok w).1 digits.lower le
    rw [digits.unique (radix_ok w).1] at low;omega
  refine ⟨small,?_⟩
  rw [List.count_append,List.count_append,List.count_replicate_self]
  split
  · omega
  next must =>
    have value := anchor (by omega)
    have ready := anchorSource first
    rw [value] at ready
    have mem := ready.resolve_left (by change w ≠ 8;omega)
    have := List.count_pos_iff.mpr mem
    omega

theorem chainLimit (found : Contains ops w k) (all : Expands {} ops xs t)
    (fits : xs.length ≤ 1128) : k ≤ if w = 0 then 4 else 5 := by
  obtain ⟨_,ds,_,pre,r,n,rfl,first,small,old,anchor,digits,depth⟩ := found
  obtain ⟨_,rfl,more⟩ := consume first all
  obtain ⟨_,rfl,_⟩ := consume (chain_ok small old anchor digits) more
  rw [List.length_append,List.length_append,List.length_replicate] at fits
  have enough : n ≤ capacity (radix (tag w)) (if w = 0 then 4 else 5) := by
    apply Nat.le_trans (show n ≤ 1128 by omega)
    by_cases zero : w = 0
    · rw [zero];decide +kernel
    · rw [tag,ite_eq_right zero,ite_eq_right zero];decide +kernel
  have le := few (radix_ok w).1 digits.lower enough
  rw [digits.unique (radix_ok w).1] at le;omega

end RCompress.Brotli.Run.Extreme
