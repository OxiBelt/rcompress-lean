import RCompress.Formats.Brotli.Snapshots.Order.ThirdDecision

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

/-- Control, score comparison and final pricing require no page or ordinal lists. -/
def plan (n b t u : Nat) (get : Aim → Cell) : Offer :=
  let p := b+1
  let l := sumOrder n b (get .sum)
  if l.point.another u t (bits n) then
    let r := bodyOrder n b (get .body)
    let best := earlier u t p l r
    if l.point.refineGap r.point u t p then
      publish u t p 3 (third n b r.point best (get .two))
    else publish u t p 2 best
  else publish u t p 1 l

theorem calls (n b t u : Nat) (get : Aim → Cell) :
    1 ≤ (plan n b t u get).calls ∧ (plan n b t u get).calls ≤ 3 := by
  simp only [plan]
  split
  · split <;> simp [publish]
  · simp [publish]

theorem one (n b u : Nat) (get : Aim → Cell) :
    plan n b (8*u) u get = publish u (8*u) (b+1) 1 (sumOrder n b (get .sum)) := by
  simp [plan,Point.another]

theorem noThird {n : Nat} (small : n ≤ 8) (b t u : Nat) {a : Bank}
    {f : Family} (v : f.Valid n) (ok : Correct f n a)
    (before : b = f.earlier.length) :
    (plan n b t u (root a)).calls ≤ 2 := by
  have le := Nat.le_trans (Family.high v (ok.1.perm .body))
    ((Snapshots.width n 3).mpr small)
  have limit : n ≤ 16 := by omega
  subst b
  simp only [plan,bodyEq v limit ok,showOrder]
  split
  · split
    next gap => have h := gap.1.2.1;omega
    next => exact Nat.le_refl _
  · exact Nat.le_succ _

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
