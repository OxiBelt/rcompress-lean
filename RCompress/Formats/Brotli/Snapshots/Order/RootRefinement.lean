import RCompress.Formats.Brotli.Snapshots.Order.RootPlan

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

def record (u : Nat) (f : Family) (r : Result) : Offer :=
  ⟨⟨u,r.order,f.price u r.order⟩,r.trace.length⟩

theorem observed (f : Family) (x : List Nat) : (showOrder f x).point = f.point x := rfl

variable {n u : Nat} {f : Family} {a : Bank}

theorem faithful (v : f.Valid n) (small : n ≤ 16) (ok : Correct f n a)
    (size : f.terminal.length ≤ 8*u) :
    plan n f.earlier.length f.terminal.length u (root a) =
      record u f ((f.schedule n u).run a.assign) := by
  have len : f.earlier.length+1 = f.pages := rfl
  simp only [plan,len,sumEq v small ok,bodyEq v small ok,observed,stable,Family.exactTrace]
  split
  · split
    next guard =>
      rw [decided v ok size guard]
      rfl
    next => rfl
  · rfl

theorem equals (v : Policy) (ok : f.Valid n) (room : f.Room)
    (small : n ≤ 16) (size : f.terminal.length ≤ 8*u) :
    plan n f.earlier.length f.terminal.length u
      (root (f.prepare v.rates v.hint v.cap n)) = assess v n u f :=
  faithful ok small (correct ok room small v.rates v.hint v.cap) size

theorem exact (v : Policy) {xs : List Nat} (ok : Scope n xs) (pos : 0 < u) :
    let f := family u xs
    Exact n xs u (plan n f.earlier.length f.terminal.length u
      (root (f.prepare v.rates v.hint v.cap n))) := by
  simp only [equals v (Tail.valid pos ok.valid) (Tail.ready pos ok.rows) ok.labels (short u xs)]
  exact prices v ok pos

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
