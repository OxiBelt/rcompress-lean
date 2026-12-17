import RCompress.Formats.Brotli.Segmentation.ObservationSets

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def adjacent : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x::y::ys => if x = y then adjacent (y::ys) else x::adjacent (y::ys)

theorem retained (x : Nat) (xs : List Nat) :
    x ∈ adjacent xs ↔ x ∈ xs := by
  match xs with
  | [] | [_] => rfl
  | a::b::bs =>
    rw [adjacent];split
    next eq => simp [eq,retained x (b::bs)]
    next => rw [List.mem_cons,retained x (b::bs),List.mem_cons (a := x) (l := b::bs)]

theorem ordered {xs : List Nat} (sorted : xs.Pairwise (· ≤ ·)) : (adjacent xs).Nodup := by
  match xs with
  | [] => exact .nil
  | [x] => simp [adjacent]
  | x::y::ys =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have ih := ordered rest
    rw [adjacent]
    split
    · exact ih
    next ne =>
      rw [List.nodup_cons,retained]
      refine ⟨?_,ih⟩
      intro h
      have a := first y List.mem_cons_self
      rcases List.mem_cons.mp h with e|inside
      · contradiction
      have b := (List.pairwise_cons.mp rest).1 x inside
      omega

def distinct (xs : List Nat) := adjacent (xs.mergeSort fun a b => decide (a ≤ b))

theorem sortedUnique (xs : List Nat) : (distinct xs).Nodup := by
  apply ordered
  have sorted := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c;simp;omega) (by intro a b;simp;omega) xs
  simpa using sorted

theorem sortedMember {xs : List Nat} {x : Nat} : x ∈ distinct xs ↔ x ∈ xs := by
  rw [distinct,retained,List.mem_mergeSort]

theorem bag (xs : List Nat) : (distinct xs).Perm xs.eraseDups := by
  apply (List.perm_ext_iff_of_nodup (sortedUnique xs) (unique xs)).mpr
  intro x
  rw [sortedMember,List.mem_eraseDups]

end Tile

end RCompress.Brotli.Segment
