import RCompress.Formats.Zstd.Joint.FeasiblePrices
import RCompress.Formats.Zstd.Joint.PriceDominance

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open LZ Box RCompress.Zstd.Quotient

variable {u : Bool} {i : Nat} {a : Graph} {t : Token} {x y : Ledger}

theorem earlier (valid : BitPath.Live a) (edge : a.Allowed i t)
    (one : Ready u (i+t.size) x) (two : Ready u (i+t.size) y)
    (old : Lower u (i+t.size) x y) :
    Lower u i (extend u t x) (extend u t y) := by
  cases t with
  | lit v =>
    refine ⟨?_,?_,?_⟩
    · rw [terminal,terminal,prepend_literal one.shape (Nat.le_refl _) (Nat.zero_le _),
        prepend_literal two.shape (Nat.le_refl _) (Nat.zero_le _)]
      exact Nat.add_le_add_right old.1 _
    · intro big
      have eq := old.2.1 (by simp [Token.size];omega)
      exact (stays _).trans (eq.trans (stays _).symm)
    · intro l c p active
      obtain ⟨_,_,_,hl,hc⟩ := bounds active
      rw [prepend_literal one.shape hl hc,prepend_literal two.shape hl hc]
      exact add_ok (old.2.2 _ _ _ (grow active)) _
  | copy d n =>
    have ⟨range,pos,hist,_⟩ := edge_copy.mp edge.1
    have nonempty : 0 < i := Nat.lt_of_lt_of_le pos hist
    have long : 3 ≤ n := Nat.le_trans valid.long range.2.2.1
    have same := old.2.1 (by simp only [Token.size];omega)
    refine ⟨?_,fun _ => rfl,?_⟩
    · have prior := old.2.2 i 1 0 (first nonempty long)
      have low := lifted one.shape two.shape one.state two.state long
        (BitPath.active valid (Nat.le_refl i) edge) (Nat.le_refl i)
        (Nat.zero_le _) same prior
      exact Nat.le_trans (Nat.le_add_right ..) low
    · intro l c p active
      obtain ⟨_,hp,_,hl,hc⟩ := bounds active
      exact lifted one.shape two.shape one.state two.state long (BitPath.active valid hp edge)
        hl hc same (old.2.2 _ _ _ (reset active long))

end RCompress.Zstd.Joined.Stored.Compact.Context
