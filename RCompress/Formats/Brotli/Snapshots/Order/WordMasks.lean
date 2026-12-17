import RCompress.Formats.Brotli.Snapshots.Order.CachedSpan

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta

abbrev Row := Band UInt16
def seedRow (xs : List Nat) : Row := init word xs
def get (b : Row) (u i : Nat) := Band.ask word b u i
def update (b : Row) (u : Nat) := Band.refresh word b u

theorem capacity (n : Nat) : word.Exact (2^n-1) ↔ n ≤ 16 := by
  rw [wordSafe,←Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  omega

variable {xs : List Nat} {n u : Nat} {b : Row}

theorem first (xs : List Nat) : Band.Ready word xs 1 (seedRow xs) := Band.start ..

theorem next (ok : Scope n xs) (ready : Band.Ready word xs u b) :
    Band.Ready word xs (u+1) (update b u) :=
  Band.advanced ((capacity n).mpr ok.labels) ok.valid ready

theorem read (ok : Scope n xs) (ready : Band.Ready word xs u b) (i : Nat) :
    get b u i = key (Page.chunk xs.toArray (8*u) i) :=
  Band.answered ((capacity n).mpr ok.labels) ok.valid ready i

theorem space (ok : Scope n xs) (ready : Band.Ready word xs u b) :
    2*b.masks.size = 2*groups xs ∧ 2*b.masks.size ≤ 8192 := by
  rw [ready.2.1]
  have le := (size xs).mpr ok.rows
  omega

theorem overflow :
    get (seedRow [16]) 1 0 = 0 ∧ key (Page.chunk [16].toArray 8 0) = 65536 :=
  by decide +kernel

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
