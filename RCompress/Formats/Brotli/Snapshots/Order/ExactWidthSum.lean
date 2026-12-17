import RCompress.Formats.Brotli.Snapshots.Order.CompiledRewards
import RCompress.Formats.Brotli.Snapshots.Pages.UnitsCost

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

theorem splitRank (p : Nat) (order xs : List Nat) :
    Page.splitRows p (rank order xs) = (Page.splitRows p xs).map (rank order) := by
  simp only [Page.splitRows,rank,List.length_map,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  rw [Page.view,Page.view,List.map_take,List.map_drop]

theorem sized (p : Nat) (order xs : List Nat) :
    Page.Ends.widths p (rank order xs) = (Page.splitRows p xs).map (width order) := by
  rw [Page.Ends.widths,splitRank,List.map_map]
  rfl

theorem storage (u : Nat) (order xs : List Nat) :
    Page.Ends.headerBytes u (rank order xs) =
      (Narrow.space (sumWidth (Page.splitRows (8*u) xs) order) *
        Page.amount (8*u) xs.length + 7)/8 := by
  rw [Page.Ends.headerBytes,sized,sumWidth]
  simp only [rank,List.length_map]

theorem admitted {n : Nat} {xs : List Nat} (allowed : xs ⊆ List.range n)
    {p : Nat} (h : 0 < p) : Admitted n (Page.splitRows p xs) :=
  fun _ hit _ hx => allowed (Page.inherited h hit hx)

theorem monotone {x y : Nat} (le : x ≤ y) : Narrow.space x ≤ Narrow.space y := by
  rw [Narrow.space_iff]
  exact Nat.lt_of_le_of_lt le (Narrow.space_iff.mp (Nat.le_refl _))

theorem noLarger {u : Nat} {order other xs : List Nat}
    (cost : sumWidth (Page.splitRows (8*u) xs) order ≤ sumWidth (Page.splitRows (8*u) xs) other) :
    Page.Ends.headerBytes u (rank order xs) ≤ Page.Ends.headerBytes u (rank other xs) := by
  rw [storage,storage]
  have := Nat.mul_le_mul_right (Page.amount (8*u) xs.length) (monotone cost)
  omega

theorem solveRow {n u : Nat} {xs : List Nat} (pos : 0 < u) (ok : xs ⊆ List.range n)
    {c : Cell} (got : synthesize n (Page.splitRows (8*u) xs) = some c)
    {order : List Nat} (competitor : order.Perm (List.range n)) :
    let selected := rank c.rev.reverse xs
    (Page.Ends.widths (8*u) selected).sum ≤ (Page.Ends.widths (8*u) (rank order xs)).sum ∧
    Page.Ends.headerBytes u selected ≤ Page.Ends.headerBytes u (rank order xs) := by
  have win := (exact (admitted ok (by omega)) got).2.2 _ competitor
  simp only [sized]
  exact ⟨win,noLarger win⟩

end Pages

end RCompress.Brotli.Snapshots.OrderDP
