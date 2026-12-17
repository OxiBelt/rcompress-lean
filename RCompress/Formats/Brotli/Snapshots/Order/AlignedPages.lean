import RCompress.Formats.Brotli.Snapshots.Order.ExactWidthSum

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

def Full (p : Nat) (xs : List Nat) := ∀ page ∈ Page.splitRows p xs, page.length = p

theorem whole {p : Nat} {xs : List Nat} (pos : 0 < p) (aligned : xs.length%p = 0) :
    Full p xs := by
  have exact : p*(xs.length/p) = xs.length := by
    have := Nat.div_add_mod xs.length p
    omega
  have upper := (Page.minimal pos).mpr (Nat.le_of_eq exact.symm)
  intro page hit
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp hit
  have bound := Nat.mul_le_mul_left p
    (Nat.le_trans (show j+1 ≤ Page.amount p xs.length from List.mem_range.mp h) upper)
  rw [Nat.mul_succ] at bound
  rw [Page.length,Nat.min_eq_left (by omega : p ≤ xs.length-p*j)]

theorem inherited {p : Nat} {xs : List Nat} (full : Full p xs) (order : List Nat) :
    Full p (rank order xs) := by
  unfold Full
  rw [splitRank]
  intro ys mem
  obtain ⟨zs,h,rfl⟩ := List.mem_map.mp mem
  rw [rank,List.length_map,full zs h]

theorem multiple {u : Nat} {ps : Sample} (h : ∀ page ∈ ps, page.length = 8*u) :
    (ps.map Page.charge).sum = u*(ps.map Narrow.width).sum := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun _ hit => h _ (List.mem_cons_of_mem _ hit))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Page.Ends.factor (h x List.mem_cons_self),
      rest,Nat.mul_add]

theorem fullBytes {u : Nat} {xs : List Nat} (full : Full (8*u) xs) (order : List Nat) :
    Page.Ends.cost u (rank order xs) = Page.Ends.headerBytes u (rank order xs) +
      u * sumWidth (Page.splitRows (8*u) xs) order := by
  rw [Page.Ends.cost,multiple (inherited full order)]
  exact congrArg (fun z => Page.Ends.headerBytes u (rank order xs) + u*z.sum)
    (sized (8*u) order xs)

theorem exactBytes {n u : Nat} {xs : List Nat} (pos : 0 < u) (ok : xs ⊆ List.range n)
    (aligned : xs.length%(8*u) = 0) {c : Cell}
    (got : synthesize n (Page.splitRows (8*u) xs) = some c)
    {order : List Nat} (other : order.Perm (List.range n)) :
    Page.Ends.cost u (rank c.rev.reverse xs) ≤ Page.Ends.cost u (rank order xs) := by
  have full := whole (by omega : 0 < 8*u) aligned
  have win := (exact (admitted ok (by omega)) got).2.2 _ other
  rw [fullBytes full,fullBytes full]
  exact Nat.add_le_add (noLarger win) (Nat.mul_le_mul_left u win)

end Pages

end RCompress.Brotli.Snapshots.OrderDP
