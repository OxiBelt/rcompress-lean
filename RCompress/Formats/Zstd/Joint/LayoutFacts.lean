import RCompress.Formats.Zstd.Joint.ResidualRadix

namespace RCompress.Zstd.Joined.Stored.Compact.Layout
open LZ

/-- Refine a delayed state by the actual total literal and match counts. -/
def Shape (l c : Nat) : Late → Prop
  | .raw => c = 0
  | .pending a b p last => a < 4 ∧ b < 3 ∧ p ≤ l ∧
    if last then a = 0 ∧ c = 1 else 2 ≤ c

theorem formed (ts : List Token) : Shape (Group.pool ts).length (count ts) (account ts).1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := limited (t::ts)
    rw [account] at h ⊢
    rw [lit_grows,seq_grows]
    cases t with
    | lit v =>
      simp only [move,dl,ds,Nat.add_zero]
      cases e : (account ts).1 <;> rw [e] at ih
      · exact ih
      · exact ⟨ih.1,ih.2.1,Nat.succ_le_succ ih.2.2.1,ih.2.2.2⟩
    | copy d n =>
      refine ⟨h.2.1,h.2.2.1,Nat.zero_le _,?_⟩
      simp only [ds,tag]
      split
      next last =>
        exact ⟨h.2.2.2 (by rw [tag];exact last),by simp [beq_iff_eq] at last;omega⟩
      next earlier =>
        simp only [beq_iff_eq] at earlier
        omega

variable {ts : List Token} {h v : Bytes}

theorem used (ok : Expands Group.limits h ts v) :
    (Group.pool ts).length + 3 * count ts ≤ v.length := by
  induction ok with
  | nil => exact Nat.le_refl _
  | @cons h t ts a b head tail ih =>
    have le := safe head
    rw [lit_grows,seq_grows,List.length_append,head.size]
    cases t
    · simp only [Token.size,dl,ds] at *;omega
    · unfold Sized at le;simp only [dl,ds] at le ⊢;omega

def Possible (u : Bool) (z : Position) :=
  ∃ l c, z.prior + l + 3*c ≤ 131072 ∧ Shape l c z.late ∧ z.key = classify u z.prior l c

theorem legal (u : Bool) {i : Nat} (ok : Expands Group.limits h ts v)
    (room : i+v.length ≤ 131072) : Possible u (atRow u i ts) :=
  ⟨_,_,show i + (Group.pool ts).length + 3*count ts ≤ _ by have := used ok;omega,formed ts,rfl⟩

end RCompress.Zstd.Joined.Stored.Compact.Layout
