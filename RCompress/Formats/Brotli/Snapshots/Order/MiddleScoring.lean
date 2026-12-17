import RCompress.Formats.Brotli.Snapshots.Order.MiddleTesting

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

/-- No terminal width is needed when comparing a requested third root. -/
def test (n b score : Nat) (r : Point) :=
  score + (r.prior+1) == b*bits n + (4*b+1)

variable {n u : Nat} {f : Family} {g : Search}

theorem qualified (ok : f.Good n g)
    (gap : (f.point (g .sum)).gap (f.point (g .body))) :
    (f.point (g .two)).last ≤ 2 ∧
      (f.point (g .two)).prior ≤ (f.point (g .sum)).prior :=
  ok.two _ (ok.perm .sum) (by rw [gap.1];decide)

theorem earned (v : f.Valid n) (ok : f.Good n g)
    (gap : (f.point (g .sum)).gap (f.point (g .body))) :
    objective (f.target n .two) (g .two) + (f.point (g .two)).prior =
      f.earlier.length*bits n + (4*f.earlier.length+1) := by
  have hi := Family.high v (ok.perm .body)
  rw [gap.2.1] at hi
  have nine := power.mp (by omega : 3 < bits n)
  have within := (qualified ok gap).1
  rw [Family.target,Family.centerPrice v (ok.perm .two),ite_eq_left ⟨by omega,within⟩,Family.prize]

theorem accepted (v : f.Valid n) (ok : f.Good n g)
    (gap : (f.point (g .sum)).gap (f.point (g .body))) :
    test n f.earlier.length (objective (f.target n .two) (g .two)) (f.point (g .body)) ↔
      (f.point (g .two)).prior = (f.point (g .body)).prior+1 := by
  rw [test,beq_iff_eq,←earned v ok gap]
  omega

theorem wins (v : f.Valid n) (ok : f.Good n g) (size : f.terminal.length ≤ 8*u)
    (guard : (f.point (g .sum)).refineGap (f.point (g .body)) u f.terminal.length f.pages) :
    test n f.earlier.length (objective (f.target n .two) (g .two)) (f.point (g .body)) ↔
      f.price u (g .two) < min (f.price u (g .sum)) (f.price u (g .body)) :=
  (accepted v ok guard.1).trans
    (centerPrice size guard (ok.sum _ (ok.perm .two)) (ok.body _ (ok.perm .two))
      (qualified ok guard.1)).symm

theorem ifAccepted (v : f.Valid n) (ok : f.Good n g)
    (gap : (f.point (g .sum)).gap (f.point (g .body)))
    (yes : test n f.earlier.length (objective (f.target n .two) (g .two)) (f.point (g .body))) :
    f.point (g .two) = (f.point (g .body)).missing :=
  hidden gap (ok.sum _ (ok.perm .two)) (ok.body _ (ok.perm .two))
    (qualified ok gap) ((accepted v ok gap).mp yes)

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
