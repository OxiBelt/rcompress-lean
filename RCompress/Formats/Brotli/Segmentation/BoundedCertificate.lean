import RCompress.Formats.Brotli.Segmentation.SortedTileKeys

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def fuse : Nat → List Nat → List Nat → List Nat
  | 0,xs,ys => xs++ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | k+1,a::xs,b::ys =>
    if a ≤ b then a::fuse k xs (b::ys) else b::fuse k (a::xs) ys

theorem mergeEq (k : Nat) (xs ys : List Nat) (ok : xs.length+ys.length ≤ k) :
    fuse k xs ys = xs.merge ys (fun a b => decide (a ≤ b)) := by
  induction k generalizing xs ys with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs;simp [fuse]
  | succ k ih =>
    cases xs with
    | nil => simp [fuse]
    | cons a xs =>
      cases ys with
      | nil => simp [fuse]
      | cons b ys =>
        simp only [List.length_cons] at ok
        rw [fuse,List.merge]
        split
        next lt => simp [lt,ih xs (b::ys) (by rw [List.length_cons];omega)]
        next lt => simp [lt,ih (a::xs) ys (by rw [List.length_cons];omega)]

def sortKeys : Nat → List Nat → List Nat
  | 0,xs => xs
  | h+1,xs =>
    let half := (xs.length+1)/2
    fuse xs.length (sortKeys h (xs.take half)) (sortKeys h (xs.drop half))

theorem sortEq (h : Nat) (xs : List Nat) (ok : xs.length ≤ 2^h) :
    sortKeys h xs = xs.mergeSort (fun a b => decide (a ≤ b)) := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortKeys]
    | cons x xs =>
      have e : xs = [] := List.length_eq_zero_iff.mp (by
        rw [Nat.pow_zero,List.length_cons] at ok;omega)
      subst xs;simp [sortKeys]
  | succ h ih =>
    rw [Nat.pow_succ] at ok
    let half := (xs.length+1)/2
    have a := List.length_take (i := half) (l := xs)
    have b := List.length_drop (i := half) (l := xs)
    unfold half at *
    rw [sortKeys,ih _ (by omega),ih _ (by omega),mergeEq _ _ _
      (by rw [List.length_mergeSort,List.length_mergeSort];omega),
        ← List.mergeSort_append _ _ (by omega) (by omega),List.take_append_drop]

def sorted (f : Bytes → Nat) := adjacent (sortKeys 10 (samples.map f))

theorem sortedEq (f : Bytes → Nat) : sorted f = distinct (samples.map f) := by
  rw [sorted,sortEq _ _ (by simp [samples]),distinct]

end Tile

end RCompress.Brotli.Segment
