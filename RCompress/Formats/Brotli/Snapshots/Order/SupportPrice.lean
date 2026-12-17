import RCompress.Formats.Brotli.Snapshots.Order.ThreeExamples

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

/-- Independently assign the lowest possible ranks on each page.
    Relaxing the common order can only reduce the width. -/
def demand (n : Nat) (xs : List Nat) := bits (cardinal n (key xs))

def floor (n : Nat) (f : Family) : Point :=
  ⟨(f.earlier.map (demand n)).sum,demand n f.terminal⟩

variable {n : Nat} {xs order : List Nat} {f : Family}

theorem lower (perm : order.Perm (List.range n)) (ok : xs ⊆ List.range n) :
    demand n xs ≤ width order xs :=
  Witness.distinctCost perm ok (unique n (key xs)) (fun _ h => (bit ..).mp (present.mp h).2)

theorem prior (perm : order.Perm (List.range n)) {ps : Sample} (ok : Admitted n ps) :
    (ps.map (demand n)).sum ≤ sumWidth ps order := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have le := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    simp only [sumWidth,List.map_cons,List.sum_cons] at le ⊢
    exact Nat.add_le_add (lower perm (ok _ List.mem_cons_self)) le

theorem dominates (perm : order.Perm (List.range n)) (ok : f.Valid n) :
    (floor n f).covers (f.point order) :=
  ⟨prior perm ok.1,Nat.add_le_add (prior perm ok.1) (lower perm ok.2)⟩

theorem gap :
    let f : Family := ⟨[[0],[1]],[]⟩
    floor 2 f = ⟨0,0⟩ ∧ ∀ order ∈ alternatives 2, (f.point order).prior = 1 := by
  decide +kernel

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
