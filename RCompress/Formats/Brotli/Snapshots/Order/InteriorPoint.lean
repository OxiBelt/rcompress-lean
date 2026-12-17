import RCompress.Formats.Brotli.Snapshots.Order.AnchorCriteria

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Point

def gap (l r : Point) := l.last = 0 ∧ r.last = 4 ∧ l.prior = r.prior+2

instance (l r : Point) : Decidable (gap l r) := by unfold gap;infer_instance

def missing (r : Point) : Point := ⟨r.prior+1,2⟩

variable {l r x : Point}

theorem outsideLeft (lo : l.leftOf x) (other : ¬ l.covers x) :
    l.total < x.total ∧ x.prior < l.prior ∧ l.last+2 ≤ x.last := by
  unfold leftOf covers total at *
  omega

theorem outsideRight (hi : r.rightOf x) (other : ¬ r.covers x) :
    r.prior < x.prior ∧ x.total < r.total ∧ x.last+2 ≤ r.last := by
  unfold rightOf covers total at *
  omega

theorem only (limit : r.last ≤ 4) (lo : l.leftOf x) (hi : r.rightOf x)
    (a : ¬ l.covers x) (b : ¬ r.covers x) : l.gap r ∧ x = r.missing := by
  have first := outsideLeft lo a
  have second := outsideRight hi b
  unfold total at first second
  refine ⟨by unfold gap;omega,?_⟩
  cases x
  simp only [missing,Point.mk.injEq] at *
  omega

theorem envelope (limit : r.last ≤ 4) (lo : l.leftOf x) (hi : r.rightOf x) :
    l.covers x ∨ r.covers x ∨ (l.gap r ∧ x = r.missing) := by
  by_cases a : l.covers x
  · exact .inl a
  by_cases b : r.covers x
  · exact .inr (.inl b)
  exact .inr (.inr (only limit lo hi a b))

theorem atMostTwo (limit : r.last ≤ 3) (lo : l.leftOf x) (hi : r.rightOf x) :
    l.covers x ∨ r.covers x := by
  rcases envelope (by omega) lo hi with a|b|⟨g,_⟩
  · exact .inl a
  · exact .inr b
  · have := g.2.1;omega

theorem unusual :
    let l := Point.mk 62 0
    let r := Point.mk 60 4
    l.gap r ∧ r.missing.bytes 2 4 17 < l.bytes 2 4 17 ∧
      r.missing.bytes 2 4 17 < r.bytes 2 4 17 := by decide +kernel

end Point

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
