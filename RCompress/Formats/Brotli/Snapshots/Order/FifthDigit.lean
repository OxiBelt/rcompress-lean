import RCompress.Formats.Brotli.Snapshots.Order.SummaryFrontiers

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

/-- The loss for the total-priority search is 5S minus the final width. -/
def unpackLeft (loss : Nat) : Point :=
  let total := (loss+4)/5
  let tail := 5*total-loss
  ⟨total-tail,tail⟩

/-- The loss for body priority is a base-five pair of prior cost and final width. -/
def unpackRight (loss : Nat) : Point :=
  let prior := loss/5
  ⟨prior,loss-5*prior⟩

theorem recoverLeft (a : Point) (valid : a.last ≤ 4) : unpackLeft a.leftCost = a := by
  have exact : (a.leftCost+4)/5 = a.total := by
    unfold Point.leftCost Point.total
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  cases a
  simp only [unpackLeft,exact,Point.mk.injEq,Point.total,Point.leftCost] at *
  omega

theorem recoverRight (a : Point) (valid : a.last ≤ 4) : unpackRight a.rightCost = a := by
  cases a
  simp only [unpackRight,Point.rightCost,Point.mk.injEq] at *
  omega

theorem collision :
    (Point.mk 0 5).leftCost = (Point.mk 4 0).leftCost ∧
    (Point.mk 0 5).rightCost = (Point.mk 1 0).rightCost := by decide +kernel

theorem bounded {a : Point} (valid : a.last ≤ 4) (size : a.prior ≤ 4*4095) :
    a.leftCost+4 < 2^17 ∧ a.rightCost < 2^17 := by
  unfold Point.leftCost Point.rightCost
  omega

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
