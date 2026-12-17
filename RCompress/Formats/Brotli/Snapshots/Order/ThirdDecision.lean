import RCompress.Formats.Brotli.Snapshots.Order.RootProposal

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

def third (n b : Nat) (r : Point) (best : Quoted) (c : Cell) :=
  if test n b c.total r then Quoted.mk r.missing c.rev.reverse else best

variable {f : Family} {n u : Nat} {a : Bank}

theorem decided (v : f.Valid n) (ok : Correct f n a) (size : f.terminal.length ≤ 8*u)
    (guard : (f.point (a.assign .sum)).refineGap (f.point (a.assign .body))
      u f.terminal.length f.pages) :
    let best := f.better u (a.assign .sum) (a.assign .body)
    third n f.earlier.length (f.point (a.assign .body)) (showOrder f best) (root a .two) =
      showOrder f (f.better u best (a.assign .two)) := by
  intro best
  have eq := wins v ok.1 size guard
  rw [third,ok.2]
  have fee : f.price u best = min (f.price u (a.assign .sum)) (f.price u (a.assign .body)) :=
    Family.resultPrice ..
  rw [←fee] at eq
  rw [Family.better]
  split
  next hit =>
    rw [ite_eq_right (Nat.not_le.mpr (eq.mp hit)),showOrder,ifAccepted v ok.1 guard.1 hit,trace]
  next skip => rw [ite_eq_left (Nat.le_of_not_gt (mt eq.mpr skip))]

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
