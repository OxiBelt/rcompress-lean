import RCompress.Formats.Brotli.Segmentation.CarryScan

namespace RCompress.Brotli.Segment

namespace Lane

/-- The final pair never sends its combined state to a successor.
    Represent it by its first element without computing a merge. -/
def shrink (d : Nat) : List Nat → List Nat
  | a::b::c::xs => merge d a b :: shrink d (c::xs)
  | [a,_] => [a]
  | xs => xs

def weave (d : Nat) : List Nat → List Nat → List Nat
  | x::_::xs,q::qs => q :: digit d x q :: weave d xs qs
  | [_],q::_ => [q]
  | _,_ => []

theorem shorter (d : Nat) (xs : List Nat) :
    (shrink d xs).length = (xs.length+1)/2 := by
  match xs with
  | [] | [_] | [_,_] => simp [shrink]
  | a::b::c::xs =>
    rw [shrink,List.length_cons,shorter d (c::xs)]
    simp only [List.length_cons];omega

theorem expand (d q : Nat) (xs : List Nat) (lo : q < d) :
    weave d xs (carry d q (shrink d xs)) = carry d q xs := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | a::b::c::xs =>
    rw [shrink,carry,weave,lookupMerge lo]
    have pos : 0 < d := by omega
    rw [expand d _ (c::xs) (indexBound pos _ _)]
    rfl

def tree (d q : Nat) : Nat → List Nat → List Nat
  | 0,[] => []
  | 0,_::_ => [q]
  | h+1,xs => weave d xs (tree d q h (shrink d xs))

theorem treeEq (d q h : Nat) (xs : List Nat) (lo : q < d) (fit : xs.length ≤ 2^h) :
    tree d q h xs = carry d q xs := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have e : xs = [] := List.length_eq_zero_iff.mp (by
        rw [List.length_cons,Nat.pow_zero] at fit;omega)
      subst xs;rfl
  | succ h ih =>
    rw [tree,ih _ (by rw [shorter];rw [Nat.pow_succ] at fit;omega),expand d q xs lo]

def height (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem height_iff (n h : Nat) : height n ≤ h ↔ n ≤ 2^h := by
  rw [height];split
  next => have := Nat.two_pow_pos h;omega
  next => rw [Nat.succ_le_iff,Nat.log2_lt (by omega)];omega

def parallel (d q : Nat) (xs : List Nat) := tree d q (height xs.length) xs

theorem parallel_eq {d q : Nat} (lt : q < d) (xs : List Nat) :
    parallel d q xs = carry d q xs :=
  treeEq d q _ xs lt ((height_iff ..).mp (Nat.le_refl _))

end Lane

end RCompress.Brotli.Segment
