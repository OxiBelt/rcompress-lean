import RCompress.Formats.Shared.Masks.LegalPage

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

structure Need where
  key : Nat
  limit : Nat
  deriving BEq, DecidableEq, Repr

def demand : List Need → Nat → Nat
  | [], _ => 0
  | x::xs, i =>
    if x.key = i then max x.limit (demand xs i) else demand xs i

theorem threshold (xs : List Need) (i u : Nat) :
    demand xs i ≤ u ↔ ∀ x ∈ xs, x.key = i → x.limit ≤ u := by
  induction xs with
  | nil => simp [demand]
  | cons x xs ih => by_cases h : x.key = i <;> simp [demand,h,ih,Nat.max_le]

theorem reached {xs : List Need} {i : Nat} (pos : 0 < demand xs i) :
    ∃ x ∈ xs, x.key = i ∧ x.limit = demand xs i := by
  induction xs with
  | nil => simp [demand] at pos
  | cons x xs ih =>
    rw [demand] at pos ⊢
    split at pos
    next hit =>
      rw [ite_eq_left hit]
      by_cases h : demand xs i ≤ x.limit
      · exact ⟨x,List.mem_cons_self,hit,(Nat.max_eq_left h).symm⟩
      · obtain ⟨y,mem,key,lim⟩ := ih (by omega)
        exact ⟨y,List.mem_cons_of_mem x mem,key,by omega⟩
    next no =>
      rw [ite_eq_right no]
      obtain ⟨y,mem,key,lim⟩ := ih pos
      exact ⟨y,List.mem_cons_of_mem x mem,key,lim⟩

theorem includes {x : Need} {xs : List Need} (mem : x ∈ xs) :
    x.limit ≤ demand xs x.key :=
  (threshold xs _ _).mp (Nat.le_refl _) x mem rfl

theorem split (xs ys : List Need) (i : Nat) :
    demand (xs++ys) i = max (demand xs i) (demand ys i) := by
  have law (u : Nat) : demand (xs++ys) i ≤ u ↔ max (demand xs i) (demand ys i) ≤ u := by
    simp [Nat.max_le,threshold,or_imp,forall_and]
  exact Nat.le_antisymm ((law _).mpr (Nat.le_refl _)) ((law _).mp (Nat.le_refl _))

theorem invariant {xs ys : List Need} (h : xs.Perm ys) : demand xs = demand ys := by
  funext i
  apply Nat.le_antisymm
  · exact (threshold ..).mpr fun x mem => (threshold ..).mp (Nat.le_refl _) x (h.mem_iff.mp mem)
  · exact (threshold ..).mpr fun y mem => (threshold ..).mp (Nat.le_refl _) y (h.mem_iff.mpr mem)

end RCompress.Shared.Masks
