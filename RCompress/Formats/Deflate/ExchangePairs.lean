import RCompress.Formats.Deflate.XLocalModel

namespace RCompress.Deflate.Describe.Transpose

theorem through (w : Nat) (xs ys : List Nat) :
    span w (xs++ys) = span w xs + if span w xs = xs.length then span w ys else 0 := by
  induction xs with
  | nil => simp [span]
  | cons u us ih =>
    by_cases eq : w = u
    · subst u
      simp only [List.cons_append,span,↓reduceIte,List.length_cons,ih]
      split <;> split <;> omega
    · simp [span,eq]

theorem across (l m : List Nat) (u w : Nat) :
    back w (l ++ u :: m) = back w m +
      if back w m = m.length ∧ u = w then back w l + 1 else 0 := by
  rw [back,List.reverse_append,List.reverse_cons,List.append_assoc,through,List.length_reverse]
  change back w m + (if back w m = m.length then span w (u :: l.reverse) else 0) = _
  rw [span]
  unfold back
  by_cases eq : u = w
  · subst u;simp
  · simp [eq,Ne.symm eq]

def middle (xs : List Nat) (i j : Nat) := (xs.drop (i+1)).take (j-i-1)

variable {xs : List Nat} {i j u : Nat}

theorem length_middle (lt : i < j) (cap : j ≤ xs.length) :
    (middle xs i j).length = j-i-1 := by
  rw [middle,List.length_take,List.length_drop];omega

theorem prefix_pair (hit : xs[i]? = some u) (lt : i < j) (v : Nat) :
    xs.take j = xs.take i ++ u :: middle xs i j ∧
    (xs.set i v).take j = xs.take i ++ v :: middle xs i j := by
  obtain ⟨left,right⟩ := factor hit v
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have take (x : Nat) :
      (xs.take i ++ x::xs.drop (i+1)).take j = xs.take i ++ x :: middle xs i j := by
    rw [List.take_append,List.take_of_length_le (by rw [List.length_take];omega),
      List.length_take,Nat.min_eq_left (by omega),show j-i = j-i-1+1 by omega,List.take_succ_cons]
    rfl
  exact ⟨(congrArg (List.take j) left).symm.trans (take u),
    (congrArg (List.take j) right).symm.trans (take v)⟩

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose

theorem back_le (w : Nat) (xs : List Nat) : back w xs ≤ xs.length := by
  have eq := congrArg List.length (after w xs.reverse).1
  simp only [List.length_append,List.length_replicate,List.length_reverse] at eq
  unfold back;omega

variable {xs : List Nat} {i j u v : Nat}

theorem corrected (hit : xs[i]? = some u) (lt : i < j) (cap : j ≤ xs.length)
    (different : u ≠ v) :
    back u ((xs.set i v).take j) = min (j-i-1) (back u (xs.take j)) ∧
    back v ((xs.set i v).take j) =
      if back v (xs.take j) = j-i-1 then j-i-1+1+back v (xs.take i)
      else back v (xs.take j) := by
  obtain ⟨first,last⟩ := prefix_pair hit lt v
  have len := length_middle lt cap
  have bound := back_le u (middle xs i j)
  rw [first,last,across,across,across,across,len]
  simp only [different,Ne.symm different,and_false,and_true,↓reduceIte,Nat.add_zero]
  constructor <;> split <;> omega

def swap (xs : List Nat) (i j u v : Nat) := (xs.set i v).set j u

theorem other (high : xs[j]? = some v) (lt : i < j) (w : Nat) :
    (xs.set i w)[j]? = some v := by
  rw [List.getElem?_set]
  split
  · omega
  · exact high

theorem still {p : Nat} (lt : i < j) :
    span p ((xs.set i v).drop (j+1)) = span p (xs.drop (j+1)) := by
  rw [List.drop_set_of_lt (by omega)]

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank

def second (p : Prices) (a : Array Site) (i j u v : Nat) :=
  let gap := j-i-1
  let old := toLeft a j v
  change p v u (if old = gap then gap+1+toLeft a i v else old) (toRight a (j+1) v)
    (min gap (toLeft a j u)) (toRight a (j+1) u)

def pair (p : Prices) (a : Array Site) (i j u v : Nat) :=
  single p a i u v + second p a i j u v

variable {xs : List Nat} {i j u v : Nat}

theorem step (x : xs[i]? = some u) (y : xs[j]? = some v) (lt : i < j)
    (different : u ≠ v) (p : Prices) :
    second p (table xs) i j u v = single p (table (xs.set i v)) j v u := by
  have le := Nat.le_of_lt (List.getElem?_eq_some_iff.mp y).choose
  have small : j ≤ (xs.set i v).length := by simpa using le
  obtain ⟨old,new⟩ := corrected x lt le different
  simp only [second,single,left xs j _ le,left xs i _ (Nat.le_trans (Nat.le_of_lt lt) le),
    left _ j _ small,right,still lt,old,new]

theorem pair_eq (x : xs[i]? = some u) (y : xs[j]? = some v) (lt : i < j)
    (different : u ≠ v) (p : Prices) :
    pair p (table xs) i j u v = (energy p (swap xs i j u v) : Int) - energy p xs := by
  rw [pair,step x y lt different,single_eq x,single_eq (other y lt _),swap]
  omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose

variable {xs : List Nat} {i j u v : Nat}

theorem exchange (hit : xs[i]? = some u) (v : Nat) : (u :: xs.set i v).Perm (v::xs) := by
  obtain ⟨a,b⟩ := factor hit v
  rw [← b]
  exact (List.perm_middle.cons _).trans ((List.Perm.swap ..).trans
    ((List.perm_middle.symm.cons _).trans (List.Perm.of_eq (congrArg (v::·) a))))

theorem reorders (x : xs[i]? = some u) (y : xs[j]? = some v) (lt : i < j) :
    (swap xs i j u v).Perm xs :=
  List.Perm.cons_inv ((exchange (other y lt v) u).trans (exchange x v))

theorem compatible (x : xs[i]? = some u) (y : xs[j]? = some v) (lt : i < j)
    (pos : 0 < u) (pos' : 0 < v) : Compatible xs (swap xs i j u v) :=
  ⟨fun _ mem _ => (reorders x y lt).mem_iff.mp mem,
    (unchanged (other y lt v) pos' pos).trans (unchanged x pos pos')⟩

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose.Cases
open Pulse.Flank

def rates (k : Nat) : Prices := fun s =>
  if s = 16 then k%8 else if s = 1 then 7 else 5

def counter := [2,1,2,2,2,2,2]

theorem wrong :
    let xs := counter
    let a := table xs
    single (rates 1) a 1 1 2 + single (rates 1) a 2 2 1 = -5 ∧
    pair (rates 1) a 1 2 1 2 = 5 ∧
    energy (rates 1) (xs.set 1 2 |>.set 2 1) = energy (rates 1) xs + 5 := by
  decide +kernel

def grid (n : Nat) := (List.range (3^n)).map fun code =>
  (List.range n).map fun i => code / (3^i) % 3

def across (k : Nat) := (List.range 318).map (fun i => if (i/(k+1))%2 = 0 then 1 else 2)

end RCompress.Deflate.Describe.Transpose.Cases
