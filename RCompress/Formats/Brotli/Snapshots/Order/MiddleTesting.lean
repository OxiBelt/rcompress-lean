import RCompress.Formats.Brotli.Snapshots.Order.AnchorDecoding

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

variable {l r c : Point} {u t p : Nat}

theorem centerCases (gap : l.gap r) (a : l.leftOf c) (b : r.rightOf c)
    (qualified : c.last ≤ 2 ∧ c.prior ≤ l.prior) :
    (c.prior = r.prior+1 ∧ c = r.missing) ∨
      (c.prior = l.prior ∧ l.covers c) := by
  cases c
  simp only [Point.gap,Point.leftOf,Point.rightOf,Point.total,Point.missing,
    Point.covers,Point.mk.injEq] at *
  omega

theorem centerPrice (size : t ≤ 8*u) (guard : l.refineGap r u t p)
    (a : l.leftOf c) (b : r.rightOf c) (qualified : c.last ≤ 2 ∧ c.prior ≤ l.prior) :
    c.bytes u t p < min (l.bytes u t p) (r.bytes u t p) ↔ c.prior = r.prior+1 := by
  rcases centerCases guard.1 a b qualified with ⟨eq,rfl⟩|⟨eq,dom⟩
  · exact ⟨fun _ => eq,fun _ => guard.2⟩
  · have le := Nat.le_trans (Nat.min_le_left (l.bytes u t p) (r.bytes u t p))
      (Point.mono dom size p)
    have hp := guard.1.2.2
    omega

theorem hidden (gap : l.gap r) (a : l.leftOf c) (b : r.rightOf c)
    (qualified : c.last ≤ 2 ∧ c.prior ≤ l.prior)
    (hit : c.prior = r.prior+1) : c = r.missing := by
  rcases centerCases gap a b qualified with h|h
  · exact h.2
  · have := gap.2.2;omega

theorem notEnough :
    let a : Point := ⟨62,0⟩
    let b : Point := ⟨62,2⟩
    a.prior = b.prior ∧ a.last ≤ 2 ∧ b.last ≤ 2 ∧
    a.bytes 2 4 17 ≠ b.bytes 2 4 17 := by decide +kernel

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
