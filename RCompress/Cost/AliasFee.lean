import RCompress.Formats.Deflate.AliasChoice

namespace RCompress.Deflate.Variant
open Wire PrefixCode RCompress.Deflate.Dynamic

variable {b : Books} {d : Nat}

theorem difference_bound (left : 0 < extension b) (right : 0 < ordinary b) (d : Nat) :
    (standard b d).length ≤ (alternate b d).length+9 ∧
    (alternate b d).length ≤ (standard b d).length+19 := by
  have one : extension b ≤ 15 := widths _
  have two : ordinary b ≤ 15 := widths _
  rw [std_cost,alt_cost];omega

def saving (b : Books) := if extension b = 0 then 0 else ordinary b-(extension b+5)

theorem exact_saving (ok : 0 < ordinary b) (d : Nat) :
    (pick b (some (.copy d 258))).length + saving b = (standard b d).length := by
  rw [pick,saving,prefer]
  simp only [decide_eq_true_eq]
  split <;> split <;> simp only [std_cost,alt_cost] <;> omega

theorem bound (b : Books) : saving b ≤ 9 := by
  have small : ordinary b ≤ 15 := widths _
  rw [saving];split <;> omega

theorem choose_iff (ok : 0 < ordinary b) :
    prefer b = true ↔ 0 < saving b := by
  rw [prefer,decide_eq_true_eq,saving];split <;> omega

theorem required (allowed : shared b d) (missing : ordinary b = 0) (present : 0 < extension b) :
    Event b.ll b.dd (some (.copy d 258)) (alternate b d) ∧
      ∀ bs, ¬ ItemSpec b.ll b.dd (some (.copy d 258)) bs := by
  refine ⟨choices.mpr ⟨allowed,Or.inr ⟨present,rfl⟩⟩,?_⟩
  intro bs
  rw [item_encoding,strict_iff,missing];simp

end RCompress.Deflate.Variant
