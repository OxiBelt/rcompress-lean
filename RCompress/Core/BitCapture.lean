import RCompress.Core.Grammar

namespace RCompress.Wire.Grammar

variable {α : Type} {g : Grammar α} {x : α} {a bs r : Bits}

/-- Retain the consumed prefix, for transformations preserving its spelling.
    The list prototype measures both tails. A cursor with absolute positions
    can instead retain the two endpoints without traversing either tail. -/
def verbatim (g : Grammar α) : Grammar (α × Bits) where
  accepts x bs := g.accepts x.1 bs ∧ x.2 = bs
  run bs := (g.run bs).map fun (x,r) => ((x,bs.take (bs.length-r.length)),r)
  correct := by
    rintro bs ⟨x,a⟩ r
    constructor
    · intro hit
      obtain ⟨⟨_,_⟩,read,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      obtain ⟨b,yes,rfl⟩ := (g.run_iff ..).mp read
      exact ⟨_,⟨yes,by simp⟩,rfl⟩
    · rintro ⟨_,⟨yes,eq⟩,rfl⟩
      dsimp only at yes eq
      subst a
      simp [g.run_append yes]

theorem verbatim_iff :
    g.verbatim.run bs = some ((x,a),r) ↔ g.accepts x a ∧ bs = a ++ r := by
  rw [run_iff]
  change (∃ b, (g.accepts x b ∧ a = b) ∧ bs = b ++ r) ↔ _
  constructor
  · rintro ⟨_,⟨yes,rfl⟩,rfl⟩
    exact ⟨yes,rfl⟩
  · exact fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩

end RCompress.Wire.Grammar
