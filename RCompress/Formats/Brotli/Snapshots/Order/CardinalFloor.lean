import RCompress.Formats.Brotli.Snapshots.Order.AnchorWitness

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Witness

variable {n d : Nat} {o xs ys xs' : List Nat}

theorem distinctCost (perm : o.Perm (List.range n)) (valid : xs ⊆ List.range n)
    (keys : ys.Nodup) (inside : ys ⊆ xs) :
    bits ys.length ≤ width o xs := by
  have covered := (threshold perm valid (width o xs)).mp (Nat.le_refl _)
  exact (Snapshots.width _ _).mpr
    (Nat.le_trans (keys.length_le_of_subset (inside.trans covered)) (List.length_take_le ..))

theorem clash (perm : o.Perm (List.range n)) (v : xs ⊆ List.range n) (v' : xs' ⊆ List.range n)
    (keys : ys.Nodup) (inside : ys ⊆ xs ++ xs') (many : 2^d < ys.length)
    (early : width o xs' ≤ d) : d < width o xs := by
  apply Nat.lt_of_not_ge
  intro both
  have covered := (threshold perm v d).mp both
  have endHit := (threshold perm v' d).mp early
  have subset : xs ++ xs' ⊆ o.take (2^d) := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => covered h) (fun h => endHit h)
  exact Nat.not_le.mpr many (Nat.le_trans (keys.length_le_of_subset (inside.trans subset))
    (List.length_take_le ..))

theorem prior (o : List Nat) :
    (specimen.point o).prior = width o pairPage + width o common + 14*width o allPage := by
  simp only [specimen,Family.point,sumWidth,List.map_append,List.map_replicate,
    List.sum_append,List.sum_replicate_nat,List.map_cons,List.map_nil,List.sum_nil,
    List.sum_cons,Nat.add_zero]

theorem bounds (perm : o.Perm (List.range 9)) :
    let p := specimen.point o
    60 ≤ p.prior ∧ (p.last ≤ 3 → 61 ≤ p.prior) ∧ (p.last ≤ 1 → 62 ≤ p.prior) := by
  have a : pairPage ⊆ List.range 9 := by decide +kernel
  have b : common ⊆ List.range 9 := by decide +kernel
  have c : allPage ⊆ List.range 9 := by decide +kernel
  have d : endPage ⊆ List.range 9 := by decide +kernel
  have x : 1 ≤ width o pairPage :=
    distinctCost perm a (ys := [0,1]) (by decide) (by decide +kernel)
  have y := distinctCost perm b (ys := List.range 8) List.nodup_range (by decide +kernel)
  have z := distinctCost perm c (ys := List.range 9) List.nodup_range (by decide +kernel)
  rw [List.length_range,show bits 8 = 3 by decide] at y
  rw [List.length_range,show bits 9 = 4 by decide] at z
  have x' : width o endPage ≤ 1 → 1 < width o pairPage :=
    clash perm a d (ys := [0,1,8]) (by decide) (by decide +kernel) (by decide)
  have y' : width o endPage ≤ 3 → 3 < width o common :=
    clash perm b d (ys := List.range 9) List.nodup_range (by decide +kernel) (by decide)
  change 60 ≤ (specimen.point o).prior ∧
    (width o endPage ≤ 3 → 61 ≤ (specimen.point o).prior) ∧
    (width o endPage ≤ 1 → 62 ≤ (specimen.point o).prior)
  rw [prior]
  omega

end Witness

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
