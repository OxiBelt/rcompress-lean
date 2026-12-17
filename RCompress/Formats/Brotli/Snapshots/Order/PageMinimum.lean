import RCompress.Formats.Brotli.Snapshots.Order.SupportPrice

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

def estimate (n u : Nat) (f : Family) :=
  (floor n f).bytes u f.terminal.length f.pages

variable {n u : Nat} {xs order : List Nat} {f : Family}

theorem optimistic (ok : f.Valid n) (size : f.terminal.length ≤ 8*u)
    (perm : order.Perm (List.range n)) : estimate n u f ≤ f.price u order :=
  Point.mono (dominates perm ok) size f.pages

theorem cost (pos : 0 < u) (ok : xs ⊆ List.range n)
    (perm : order.Perm (List.range n)) :
    estimate n u (family u xs) ≤ Page.Ends.quote u (rank order xs) := by
  rw [Page.Ends.quote,ite_eq_right (Nat.ne_of_gt pos),bill pos]
  exact optimistic (valid pos ok) (short ..) perm

theorem safe (pos : 0 < u) (ok : xs ⊆ List.range n) {inc : Nat}
    (pruned : inc ≤ estimate n u (family u xs))
    (perm : order.Perm (List.range n)) :
    inc ≤ emitted u xs order := by
  rw [emitted,physical pos]
  exact Nat.le_trans pruned (optimistic (valid pos ok) (short ..) perm)

/-- A strict gap can remain even in the physical price. -/
theorem loose :
    let xs := List.replicate 8 0 ++ List.replicate 8 1
    estimate 2 1 (family 1 xs) = 0 ∧
    ∀ o ∈ alternatives 2, (family 1 xs).price 1 o = 2 := by decide +kernel

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
