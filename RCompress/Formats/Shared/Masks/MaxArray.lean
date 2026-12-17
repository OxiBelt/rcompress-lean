import RCompress.Formats.Shared.Masks.DemandJoin

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

def reserve (a : Array Nat) (x : Need) :=
  a.modify x.key fun k => max k x.limit

def insertAll (a : Array Nat) (xs : List Need) := xs.foldl reserve a

def capacities (count : Nat) (xs : List Need) :=
  insertAll (Array.replicate count 0) xs

theorem stable (a : Array Nat) (xs : List Need) :
    (insertAll a xs).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (reserve a x)).trans Array.size_modify

theorem contents (a : Array Nat) (xs : List Need) (i : Nat) :
    (insertAll a xs)[i]? = a[i]?.map (fun k => max k (demand xs i)) := by
  induction xs generalizing a with
  | nil => cases h : a[i]? <;> simp [insertAll,demand,h]
  | cons x xs ih =>
    change (insertAll (reserve a x) xs)[i]? = _
    rw [ih,reserve,Array.getElem?_modify,demand]
    by_cases h : x.key = i <;> cases a[i]? <;> simp [h,Nat.max_assoc]

theorem size (count : Nat) (xs : List Need) : (capacities count xs).size = count := by
  simp [capacities,stable]

theorem cap (xs : List Need) {i count : Nat} (h : i < count) :
    (capacities count xs)[i]? = some (demand xs i) := by
  simp [capacities,contents,h]

theorem chunks (a : Array Nat) (xs ys : List Need) :
    insertAll a (xs++ys) = insertAll (insertAll a xs) ys := List.foldl_append

theorem immaterial {xs ys : List Need} (count : Nat) (perm : xs.Perm ys) :
    capacities count xs = capacities count ys := by
  apply Array.ext_getElem?
  intro i
  simp only [capacities,contents,invariant perm]

end RCompress.Shared.Masks
