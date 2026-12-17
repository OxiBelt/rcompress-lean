import RCompress.Formats.Brotli.Snapshots.Order.OverlapKeys

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Indices and widths are expressed in groups of eight original ordinals. -/
def span (xs : List Nat) (j w : Nat) := key ((xs.drop (8*j)).take (8*w))

def groups (xs : List Nat) := Page.amount 8 xs.length

theorem page (xs : List Nat) (u i : Nat) :
    key (Page.chunk xs.toArray (8*u) i) = span xs (u*i) u := by
  rw [Page.view,span,Nat.mul_assoc]

theorem initial (xs : List Nat) (j : Nat) :
    span xs j 1 = key (Page.chunk xs.toArray 8 j) := by rw [Page.view];rfl

theorem past {xs : List Nat} {j : Nat} (high : groups xs ≤ j) (w : Nat) :
    span xs j w = 0 := by
  have le := (Page.minimal (by decide : 0 < 8)).mp high
  simp [span,List.drop_eq_nil_of_le le,key]

theorem merge (xs : List Nat) (j w : Nat) :
    span xs j w ||| span xs (j+w) w = span xs j (2*w) := by
  rw [span,span,span,Nat.two_mul,Nat.mul_add,Nat.mul_add,←List.drop_drop,disjoint]

theorem hit (xs : List Nat) (j : Nat) {s w : Nat} (small : s ≤ w) :
    span xs j w ||| span xs (j+s) w = span xs j (s+w) := by
  rw [span,span,span,Nat.mul_add,Nat.mul_add,←List.drop_drop,overlap _ (Nat.mul_le_mul_left 8 small)]

theorem limit {n : Nat} {xs : List Nat} (ok : xs ⊆ List.range n) (j w : Nat) :
    span xs j w < 2^n := by
  apply OrderDP.bounded
  intro x h
  exact List.mem_range.mp (ok (List.mem_of_mem_drop (List.mem_of_mem_take h)))

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
