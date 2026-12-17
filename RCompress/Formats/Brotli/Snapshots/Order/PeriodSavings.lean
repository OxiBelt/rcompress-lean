import RCompress.Formats.Brotli.Snapshots.Order.SharedPeriod

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

/-- Stable promotion of a predicted subset, preserving all alternatives. -/
def priority (hot : Nat → Bool) (us : List Nat) :=
  us.filter hot ++ us.filter (fun i => !hot i)

theorem menu (hot : Nat → Bool) (us : List Nat) : (priority hot us).Perm us :=
  List.filter_append_perm _ _

variable {base vs : List UInt64} {us ts : List Nat}

theorem transfer (h k : Filter) (v w : Policy) (ok : Eligible base vs) (sub : ts ⊆ us) :
    (make h v us base vs).bytes ≤ (make k w ts base vs).bytes := by
  have ready := valid k w ts ok
  have hit : (propose k w ts base vs).best.unit ∈ 0::us :=
    (List.cons_subset_cons 0 sub) ready.2
  exact wins h v ok hit (mapped ok.1 ready.1.1)

theorem reorder (h k : Filter) (v w : Policy) (ok : Eligible base vs) (perm : us.Perm ts) :
    (make h v us base vs).bytes = (make k w ts base vs).bytes :=
  Nat.le_antisymm (transfer h k v w ok (fun _ a => perm.mem_iff.mpr a))
    (transfer k h w v ok (fun _ a => perm.mem_iff.mp a))

theorem identicalCount (len : Nat) (perm : us.Perm ts) :
    relevant len us = relevant len ts := List.Perm.countP_eq _ perm

theorem strictChange (a b : Proposal) (same : a.bytes = b.bytes) (diff : a ≠ b) :
    prefer a b ≠ prefer b a := by
  rw [stable (Nat.le_of_eq same),stable (Nat.le_of_eq same.symm)]
  exact diff

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
