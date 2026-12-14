import RCompress.Algorithms.AliasExtreme

namespace RCompress.Deflate.Variant.Tag
open LZ Wire RCompress.Deflate.Dynamic

variable {ts : List Token} {bs : Bits} {b : Books} {k : Nat}

theorem dominated (tag : Tag b ts bs k) (used : 0 < k) (both : 0 < ordinary b) :
    (Learn.solve ts).length < bs.length := by
  have source := tagged.mpr ⟨_,tag⟩
  have valid := Repair.fallback source
  have active := tag.conditions.2.1 used
  rcases Nat.lt_or_ge (ordinary b) (extension b+5) with low|low
  · have haveCode := (Repair.possible source).mpr (Or.inl both)
    have data := Events.strict (body_encoding.mpr ⟨haveCode,rfl⟩)
    exact Nat.lt_of_le_of_lt (Learn.optimal data) (strict_cheaper tag used low)
  · have alt := (uniform source active).2
    obtain ⟨in284,no285⟩ := Learn.edge valid (Nat.lt_of_lt_of_le used tag.conditions.1)
    have shorter := Learn.shrink (Learn.fit valid true) alt (Training.end_used _) in284
      (by decide) no285 both
    apply Nat.lt_of_le_of_lt (Learn.lower ts true)
    apply Nat.lt_of_lt_of_le _ (all_cheaper tag active low)
    rw [Learn.data,Learn.measure,Learn.measure]
    exact shorter

theorem no_mix (tag : Tag b ts bs k) (best : bs.length ≤ (Learn.solve ts).length) :
    k = 0 ∨ (ordinary b = 0 ∧ k = count258 ts) := by
  by_cases positive : 0 < k
  · have zero : ordinary b = 0 := by
      apply Classical.byContradiction
      intro ne
      exact Nat.not_lt_of_le best (dominated tag positive (by omega))
    have limits := tag.conditions
    exact Or.inr ⟨zero,by omega⟩
  · exact Or.inl (by omega)

theorem dichotomy (source : Events b.ll b.dd ts bs)
    (best : bs.length ≤ (Learn.solve ts).length) :
    BodySpec b.ll b.dd ts bs ∨ (ordinary b = 0 ∧ 0 < count258 ts ∧
      Tag b ts bs (count258 ts)) := by
  obtain ⟨n,tag⟩ := tagged.mp source
  by_cases zero : n = 0
  · exact Or.inl (ordinary_only.mp (zero ▸ tag))
  obtain ⟨no,same⟩ := (no_mix tag best).resolve_left zero
  exact Or.inr ⟨no,by omega,same ▸ tag⟩

theorem fixed_tie (tag : Tag b ts bs k) (used : 0 < k) (mixed : k < count258 ts) :
    bs.length ≤ (shortest b ts).length ↔ ordinary b = extension b+5 := by
  have src := tagged.mpr ⟨_,tag⟩
  constructor
  · intro minCost
    have live := tag.conditions.2.1 used
    have standard := (Repair.possible src).mpr (Or.inl (tag.conditions.2.2 mixed))
    have strict := Nat.le_trans minCost (optimal (Events.strict (body_encoding.mpr ⟨standard,rfl⟩))).2
    have upper := uniform src live
    have alt := Nat.le_trans minCost (optimal (tagged.mpr ⟨_,upper.1⟩)).2
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro lt
      have gap := Nat.mul_lt_mul_of_pos_left lt (Nat.sub_pos_of_lt mixed)
      rw [Nat.sub_mul,Nat.sub_mul] at gap
      have left := Nat.mul_le_mul_right (extension b+5) tag.conditions.1
      have right := Nat.mul_le_mul_right (ordinary b) tag.conditions.1
      have full := upper.1.length
      have cost := tag.length
      omega
    · exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_le strict (strict_cheaper tag used lt))
  · intro eq
    obtain ⟨_,other⟩ := tagged.mp (optimal src).1
    have a := tag.length
    have c := other.length
    rw [eq] at a c
    omega

end RCompress.Deflate.Variant.Tag
