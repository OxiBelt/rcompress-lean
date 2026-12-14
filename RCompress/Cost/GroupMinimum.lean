import RCompress.Cost.GroupWitness

namespace RCompress.Brotli.Common.Witness

def population : Numbering Family :=
  (Numbering.numbers 46 (by decide)).pair (Numbering.numbers count (by decide))

theorem size_bound : 2^67 < population.count := by decide +kernel

theorem distinct {v u : Family}
    (same : ∀ c, c ≤ dictionary →
      (Supports dictionary c [sample v] ↔ Supports dictionary c [sample u])) : v = u := by
  obtain ⟨_,_,pv,lv,_⟩ := parameters v
  obtain ⟨_,_,pu,lu,_⟩ := parameters u
  have top := same (cut v) lv
  have other := same (cut u) lu
  rw [distinguish,distinguish] at top other
  have eq : cut v = cut u := by
    have one := top.mp (.inr (.inl rfl))
    have two := other.mpr (.inr (.inl rfl))
    omega
  have point := same (2^level v) (Nat.le_trans (Nat.le_of_lt pv) lv)
  rw [distinguish,distinguish] at point
  have low := point.mp (.inr (.inr ⟨pv,first _⟩))
  have possible : Gap (level u) (2^level v) := by
    rcases low with h|h|h
    · have := Nat.two_pow_pos (level v);omega
    · omega
    · exact h.2
  have origin := disjoint (Nat.two_pow_pos _) (first _) possible
  apply Prod.ext
  · apply Fin.ext
    unfold level at origin;omega
  · apply Fin.ext
    unfold cut at eq;omega

/-- Even a single active site, one client and a fixed dictionary
    length produce too many decision patterns for 67 bits. -/
theorem minimum {n : Nat} (store : List Client → BitVec n)
    (exact : ∀ x y, Valid dictionary x → Valid dictionary y → store x = store y →
      ∀ c, c ≤ dictionary → (Supports dictionary c x ↔ Supports dictionary c y)) : 68 ≤ n := by
  let code (v : Family) := (store [sample v]).toNat
  have need : population.count ≤ 2^n :=
    population.minimum code (fun x y eq => distinct
      (exact _ _ (valid x) (valid y) (BitVec.eq_of_toNat_eq eq))) _
      (fun x => (store [sample x]).isLt)
  by_cases small : n ≤ 67
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    have := size_bound;omega
  · omega

end RCompress.Brotli.Common.Witness
