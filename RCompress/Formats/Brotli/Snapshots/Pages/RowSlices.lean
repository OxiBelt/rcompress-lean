

import RCompress.Core.ByteDirectory

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

def amount (p n : Nat) := if n = 0 then 0 else (n-1)/p+1

def chunk (a : Array Nat) (p j : Nat) :=
  (a.extract (p*j) (p*j+p)).toList

def splitRows (p : Nat) (xs : List Nat) :=
  let a := xs.toArray
  (List.range (amount p xs.length)).map (chunk a p)

theorem count (p : Nat) (xs : List Nat) :
    (splitRows p xs).length = amount p xs.length := by simp [splitRows]

theorem view (p j : Nat) (xs : List Nat) :
    chunk xs.toArray p j = (xs.drop (p*j)).take p := by
  rw [chunk,Array.toList_extract,List.toList_toArray,List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

theorem length (p j : Nat) (xs : List Nat) :
    (chunk xs.toArray p j).length = min p (xs.length-p*j) := by
  rw [view,List.length_take,List.length_drop]

theorem valid {i : Nat} {xs : List Nat} (h : i < xs.length) (p : Nat) :
    i/p < amount p xs.length := by
  have := Nat.div_le_div_right (show i ≤ xs.length-1 by omega) (c := p)
  unfold amount;split <;> omega

theorem atPage {j : Nat} {xs : List Nat} {p : Nat} (h : j < amount p xs.length) :
    (splitRows p xs)[j]? = some (chunk xs.toArray p j) := by
  simp [splitRows,List.getElem?_range h]

theorem atWord {p : Nat} (pos : 0 < p) (i : Nat) (xs : List Nat) :
    (chunk xs.toArray p (i/p))[i%p]? = xs[i]? := by
  rw [view,List.getElem?_take,ite_eq_left (Nat.mod_lt i pos),List.getElem?_drop,
    Nat.div_add_mod]

theorem access {p : Nat} (pos : 0 < p) {i : Nat} {xs : List Nat} (h : i < xs.length) :
    ((splitRows p xs)[i/p]?).bind (fun row => row[i%p]?) = xs[i]? := by
  rw [atPage (valid h p),Option.bind_some,atWord pos]

end RCompress.Brotli.Snapshots.Page
