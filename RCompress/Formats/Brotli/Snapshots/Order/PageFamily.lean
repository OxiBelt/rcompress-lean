import RCompress.Formats.Brotli.Snapshots.Order.HeaderCliff
import RCompress.Formats.Brotli.Snapshots.Order.WidthSum

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

structure Family where
  earlier : Sample
  terminal : List Nat

namespace Family

def Valid (f : Family) (n : Nat) :=
  Admitted n f.earlier ∧ f.terminal ⊆ List.range n

def pages (f : Family) := f.earlier.length+1
def point (f : Family) (order : List Nat) : Point :=
  ⟨sumWidth f.earlier order,width order f.terminal⟩

def price (f : Family) (u : Nat) (order : List Nat) :=
  (f.point order).bytes u f.terminal.length f.pages

def Winner (f : Family) (n u : Nat) (order : List Nat) :=
  order.Perm (List.range n) ∧
    ∀ other, other.Perm (List.range n) → f.price u order ≤ f.price u other

variable {f : Family} {n : Nat} {order : List Nat}

theorem high (v : f.Valid n) (perm : order.Perm (List.range n)) :
    (f.point order).last ≤ bits n := enough perm v.2

theorem low (v : f.Valid n) (perm : order.Perm (List.range n)) :
    (f.point order).prior ≤ f.earlier.length*bits n := by
  have h := account perm v.1
  rw [←h];exact Nat.le_add_left ..

theorem four (n : Nat) : bits n ≤ 4 ↔ n ≤ 16 := Snapshots.width n 4

theorem bounded (v : f.Valid n) (perm : order.Perm (List.range n)) (small : n ≤ 16) :
    (f.point order).last ≤ 4 ∧ (f.point order).prior ≤ f.earlier.length*4 := by
  have h := (four n).mpr small
  exact ⟨Nat.le_trans (high v perm) h,
    Nat.le_trans (low v perm) (Nat.mul_le_mul_left _ h)⟩

theorem joined (f : Family) (order : List Nat) :
    (f.point order).total = sumWidth (f.earlier ++ [f.terminal]) order := by
  simp [point,Point.total,sumWidth]

theorem priorAccount (v : f.Valid n) (perm : order.Perm (List.range n)) :
    objective (reward n f.earlier) order + (f.point order).prior = f.earlier.length*bits n :=
  account perm v.1

theorem lastAccount (v : f.Valid n) (perm : order.Perm (List.range n)) :
    objective (utility n (key f.terminal)) order + (f.point order).last = bits n :=
  balance perm v.2

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
