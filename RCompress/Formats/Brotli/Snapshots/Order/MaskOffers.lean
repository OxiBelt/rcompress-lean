import RCompress.Formats.Brotli.Snapshots.Order.DirectMasks

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

@[noinline] def price (v : Policy) (n u : Nat) (s : SummaryRow) :=
  let a := s.prepare v n
  plan n s.masks.length s.count u (root a)

@[noinline] def trial (v : Policy) (n len u : Nat) (b : Row) :=
  price v n u (collect b len u)

variable {n u : Nat} {f : Family} {xs : List Nat} {b : Row}

theorem sufficient (v : Policy) (ok : f.Valid n) (room : f.Room)
    (small : n ≤ 16) (size : f.terminal.length ≤ 8*u) :
    price v n u (summarize f) = assess v n u f := by
  rw [price,compatible]
  have count : (summarize f).masks.length = f.earlier.length := by simp [summarize]
  rw [count]
  exact equals v ok room small size

theorem compiled (v : Policy) (ok : Scope n xs) (h : Band.Ready word xs u b) :
    trial v n xs.length u b = assess v n u (family u xs) := by
  have pos := Nat.lt_of_lt_of_le (monotoneWidth h.1).1 h.1.1
  rw [trial,recovered ok h,sufficient v (Tail.valid pos ok.valid) (Tail.ready pos ok.rows)
    ok.labels (short u xs)]

theorem optimal (v : Policy) (ok : Scope n xs) (h : Band.Ready word xs u b) :
    Exact n xs u (trial v n xs.length u b) := by
  have pos := Nat.lt_of_lt_of_le (monotoneWidth h.1).1 h.1.1
  rw [compiled v ok h]
  exact prices v ok pos

theorem replace (v : Policy) {g : Family} (ok : f.Valid n) (ok' : g.Valid n)
    (room : f.Room) (room' : g.Room) (small : n ≤ 16)
    (size : f.terminal.length ≤ 8*u) (same : summarize f = summarize g) :
    assess v n u f = assess v n u g := by
  have eq : f.terminal.length = g.terminal.length := congrArg SummaryRow.count same
  rw [←sufficient v ok room small size,same,sufficient v ok' room' small (eq ▸ size)]

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
