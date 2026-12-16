import RCompress.Formats.Brotli.Scalars.MaskCriterion

namespace RCompress.Brotli.Scalars

namespace Mask

def refineBy (a b : Mask) : Mask := if a.Allows b.first then b else reject

def meet (a b : Mask) := if a.step ≤ b.step then refineBy a b else refineBy b a

theorem refinement {a b : Mask} (le : a.step ≤ b.step) (p : Parameter) :
    (refineBy a b).Allows p ↔ a.Allows p ∧ b.Allows p := by
  unfold refineBy
  split
  next yes => exact ⟨fun h => ⟨(test le h).mpr yes,h⟩,And.right⟩
  next no => exact ⟨fun h => (bottom _ h).elim,fun h => (no ((test le h.2).mp h.1)).elim⟩

theorem intersection (a b : Mask) (p : Parameter) :
    (meet a b).Allows p ↔ a.Allows p ∧ b.Allows p := by
  rw [meet]
  split
  next h => exact refinement h p
  next h => exact (refinement (Nat.le_of_not_ge h) p).trans and_comm

theorem contained (a b : Mask) : meet a b = a ∨ meet a b = b ∨ meet a b = reject := by
  unfold meet refineBy
  split <;> split <;> simp

theorem represents (a : Mask) : a ≠ reject ↔ ∃ p, a.Allows p :=
  ⟨fun h => ⟨_,accepts h⟩,fun ⟨_,ok⟩ => ok.1⟩

theorem clash (a b : Mask) :
    meet a b = reject ↔ ¬ ∃ p, a.Allows p ∧ b.Allows p := by
  simp only [← intersection,← represents]
  exact ⟨fun e ne => ne e,fun h => Classical.byContradiction h⟩

theorem incompatible :
    (∃ p, (low7 1).Allows p) ∧ (∃ p, (low11 2).Allows p) ∧
      meet (low7 1) (low11 2) = reject :=
  ⟨⟨1,by decide⟩,⟨2,by decide⟩,by decide⟩

end Mask

end RCompress.Brotli.Scalars
