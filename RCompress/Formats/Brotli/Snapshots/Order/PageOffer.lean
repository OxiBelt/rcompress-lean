import RCompress.Formats.Brotli.Snapshots.Order.ProposedOrder

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

structure Offer where
  row : Proposal
  calls : Nat
  deriving Repr, BEq

@[noinline] def assess (v : Policy) (n u : Nat) (f : Family) : Offer :=
  let r := f.search v.rates v.hint v.cap n u
  ⟨⟨u,r.order,f.price u r.order⟩,r.trace.length⟩

/-- Contract of the price-only solver under the outer size and support guards. -/
structure Exact (n : Nat) (xs : List Nat) (u : Nat) (a : Offer) : Prop where
  period : a.row.unit = u
  accurate : a.row.Accurate n xs
  best : ∀ other, other.Perm (List.range n) →
    a.row.bytes ≤ Page.Ends.quote u (rank other xs)
  calls : 1 ≤ a.calls ∧ a.calls ≤ 3

variable {n u : Nat} {xs : List Nat}

theorem prices (v : Policy) (s : Scope n xs) (pos : 0 < u) :
    Exact n xs u (assess v n u (family u xs)) := by
  let f := family u xs
  have opt := Family.optimum v.rates v.hint v.cap (valid pos s.valid)
    (ready pos s.rows) s.labels (short u xs)
  have trace := Family.limits f n u (f.prepare v.rates v.hint v.cap n).assign
  refine ⟨rfl,⟨opt.1,?_⟩,?_,trace.1,trace.2.1⟩
  · simp only [assess,Page.Ends.quote,ite_eq_right (Nat.ne_of_gt pos),bill pos]
  · intro other p
    rw [Page.Ends.quote,ite_eq_right (Nat.ne_of_gt pos),bill pos]
    exact opt.2 other p

theorem calls (v : Policy) (n u : Nat) (f : Family) :
    1 ≤ (assess v n u f).calls ∧ (assess v n u f).calls ≤ 3 := by
  have h := Family.limits f n u (f.prepare v.rates v.hint v.cap n).assign
  exact ⟨h.1,h.2.1⟩

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
