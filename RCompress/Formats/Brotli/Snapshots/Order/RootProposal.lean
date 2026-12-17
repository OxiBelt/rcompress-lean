import RCompress.Formats.Brotli.Snapshots.Order.OptimumCell

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

structure Quoted where
  point : Point
  order : List Nat
  deriving Repr, BEq

def showOrder (f : Family) (o : List Nat) : Quoted := ⟨f.point o,o⟩

def sumOrder (n b : Nat) (cell : Cell) : Quoted :=
  ⟨left n b cell.total,cell.rev.reverse⟩

def bodyOrder (n b : Nat) (cell : Cell) : Quoted :=
  ⟨right n b cell.total,cell.rev.reverse⟩

def earlier (u t p : Nat) (x y : Quoted) :=
  if x.point.bytes u t p ≤ y.point.bytes u t p then x else y

def publish (u t p calls : Nat) (a : Quoted) : Offer :=
  ⟨⟨u,a.order,a.point.bytes u t p⟩,calls⟩

variable {f : Family} {n : Nat} {a : Bank}

theorem sumEq (v : f.Valid n) (small : n ≤ 16) (ok : Correct f n a) :
    sumOrder n f.earlier.length (root a .sum) = showOrder f (a.assign .sum) := by
  rw [sumOrder,leftRoot v small ok,trace];rfl

theorem bodyEq (v : f.Valid n) (small : n ≤ 16) (ok : Correct f n a) :
    bodyOrder n f.earlier.length (root a .body) = showOrder f (a.assign .body) := by
  rw [bodyOrder,rightRoot v small ok,trace];rfl

theorem stable (f : Family) (u : Nat) (x y : List Nat) :
    earlier u f.terminal.length f.pages (showOrder f x) (showOrder f y) =
      showOrder f (f.better u x y) := by
  rw [earlier,Family.better]
  change (if f.price u x ≤ f.price u y then _ else _) = _
  split <;> rfl

theorem exactOffer (f : Family) (u : Nat) (r : Result) :
    publish u f.terminal.length f.pages r.trace.length (showOrder f r.order) =
      ⟨⟨u,r.order,f.price u r.order⟩,r.trace.length⟩ := rfl

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
