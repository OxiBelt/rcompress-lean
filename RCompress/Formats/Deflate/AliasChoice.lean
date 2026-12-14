import RCompress.Formats.Deflate.AliasWidth

namespace RCompress.Deflate.Variant
open Wire PrefixCode LZ RCompress.Deflate.Dynamic

def prefer (b : Books) :=
  decide (0 < extension b ∧ (ordinary b = 0 ∨ extension b+5 < ordinary b))

def pick (b : Books) : Item → Bits
  | some (.copy d 258) => if prefer b then alternate b d else standard b d
  | i => emit b.ll b.dd i

variable {b : Books} {d : Nat} {i : Item} {bs : Bits}

theorem special (ok : Event b.ll b.dd (some (.copy d 258)) bs) :
    Event b.ll b.dd (some (.copy d 258)) (pick b (some (.copy d 258))) ∧
    (pick b (some (.copy d 258))).length ≤ bs.length := by
  obtain ⟨source,alt⟩ := choices.mp ok
  rw [choices,pick]
  simp only [prefer,decide_eq_true_eq]
  rcases alt with ⟨_,rfl⟩|⟨_,rfl⟩ <;> split <;> simp only [std_cost,alt_cost] <;> grind

theorem best (ok : Event b.ll b.dd i bs) :
    Event b.ll b.dd i (pick b i) ∧ (pick b i).length ≤ bs.length := by
  by_cases specialCase : ∃ d, i = some (.copy d 258)
  · obtain ⟨_,rfl⟩ := specialCase
    exact special ok
  have old : permitted b.ll b.dd i ∧ bs = emit b.ll b.dd i := by
    rcases encoding.mp ok with std | ⟨dist,eq,_⟩
    · exact std
    · exact False.elim (specialCase ⟨_,eq⟩)
  have eq : pick b i = emit b.ll b.dd i := by
    unfold pick
    split
    · exact False.elim (specialCase ⟨_,rfl⟩)
    · rfl
  rw [eq,← old.2];exact ⟨ok,Nat.le_refl _⟩

theorem recover (ok : Event b.ll b.dd i bs) (tail : Bits) :
    read b.ll b.dd (pick b i++tail) = some (i,tail) := consume (best ok).1 tail

end RCompress.Deflate.Variant
