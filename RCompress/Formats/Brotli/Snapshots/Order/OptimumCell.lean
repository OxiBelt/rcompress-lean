import RCompress.Formats.Brotli.Snapshots.Order.MiddleScoring

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

@[noinline] def root (a : Bank) (k : Aim) := packed.optimize a.labels (a.fee k)

def Correct (f : Family) (n : Nat) (a : Bank) :=
  f.Good n a.assign ∧ ∀ k, (root a k).total = objective (f.target n k) (a.assign k)

variable {f : Family} {n : Nat} {a : Bank}

theorem trace (a : Bank) (k : Aim) : (root a k).rev.reverse = a.assign k := rfl

theorem correct (v : f.Valid n) (room : f.Room) (small : n ≤ 16) (r : Rates)
    (hint cap : Nat) : Correct f n (f.prepare r hint cap n) := by
  refine ⟨Family.prepared v room small r hint cap,?_⟩
  intro k
  have eq := localize packed (Family.sameFee f r hint cap n k)
  rw [Family.verified room small k] at eq
  change (packed.optimize n ((f.prepare r hint cap n).fee k)).total = _
  rw [eq,Family.correct r hint cap room small k]
  exact (OrderDP.optimum ..).2.1

theorem leftRoot (v : f.Valid n) (small : n ≤ 16) (ok : Correct f n a) :
    left n f.earlier.length (root a .sum).total = f.point (a.assign .sum) := by
  rw [ok.2];exact first v small (ok.1.perm .sum)

theorem rightRoot (v : f.Valid n) (small : n ≤ 16) (ok : Correct f n a) :
    right n f.earlier.length (root a .body).total = f.point (a.assign .body) := by
  rw [ok.2];exact second v small (ok.1.perm .body)

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
