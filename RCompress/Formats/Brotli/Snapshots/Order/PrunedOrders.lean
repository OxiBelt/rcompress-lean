import RCompress.Formats.Brotli.Snapshots.Order.TraceRequests

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Family

variable {n u : Nat} {f : Family} {g : Search}

theorem selects (v : f.Valid n) (small : n ≤ 16) (ok : f.Good n g)
    (size : f.terminal.length ≤ 8*u) :
    f.Winner n u ((f.schedule n u).run g).order := by
  rw [exactTrace]
  split
  · split
    · refine ⟨resultPerm _ _ (resultPerm _ _ (ok.perm .sum) (ok.perm .body))
        (ok.perm .two),?_⟩
      intro x p
      simp only [resultPrice]
      exact allThree v small ok size x p
    next stop =>
      refine ⟨resultPerm _ _ (ok.perm .sum) (ok.perm .body),?_⟩
      intro x p
      simp only [resultPrice]
      exact Point.pair size (bounded v (ok.perm .body) small).1 (ok.sum x p) (ok.body x p) stop
  next stop =>
    refine ⟨ok.perm .sum,?_⟩
    intro x p
    exact Point.skip size (ok.sum x p) (high v p) stop f.pages

def search (f : Family) (r : Zeta.Rates) (hint cap n u : Nat) : Result :=
  let bank := f.prepare r hint cap n
  (f.schedule n u).run bank.assign

theorem optimum (r : Zeta.Rates) (hint cap : Nat) (v : f.Valid n)
    (room : f.Room) (small : n ≤ 16) (size : f.terminal.length ≤ 8*u) :
    f.Winner n u (f.search r hint cap n u).order :=
  selects v small (prepared v room small r hint cap) size

theorem invariant (r : Zeta.Rates) (hint cap : Nat) (room : f.Room) (small : n ≤ 16) (u : Nat) :
    f.search r hint cap n u = (f.schedule n u).run (f.ideal n) := by
  have eq : (f.prepare r hint cap n).assign = f.ideal n :=
    funext fun k => correct r hint cap room small k
  rw [search,eq]

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
