import RCompress.Algorithms.SideMask
import RCompress.Algorithms.Credit.SpanCapsule

namespace RCompress.Adler.Recover
open LZ

def Sparse (h : Bytes) (js : List Nat) :=
  ∀ j, j < h.length → j ∉ js → peek h j = 0

def subsetBytes (js : List Nat) (h : Bytes) :=
  Credit.collect (keep js) h.reverse.toArray

def place (n : Nat) (js : List Nat) (xs : Bytes) :=
  (Credit.scatter js xs (Array.replicate n 0)).toList.reverse

variable {h xs : Bytes} {n : Nat} {js : List Nat}

theorem lengthPlace (n : Nat) (js : List Nat) (xs : Bytes) :
    (place n js xs).length = n := by simp [place,Credit.scatter_size]

theorem blank (n : Nat) (js : List Nat) (xs : Bytes) : Sparse (place n js xs) js := by
  intro j fit absent
  rw [lengthPlace] at fit
  rw [atEnd (show j < (place n js xs).length by rwa [lengthPlace]),place,List.reverse_reverse,
    Array.getElem?_toList,Credit.untouched absent,Array.getElem?_eq_getElem
    (by rwa [Array.size_replicate]),Array.getElem_replicate]
  rfl

theorem readPlace (unique : js.Nodup) (size : xs.length = js.length)
    (fit : ∀ i ∈ js, i < n) :
    js.map (peek (place n js xs)) = xs := by
  have e := Credit.identity (a := Array.replicate n 0) unique
    (fun i m => by rw [Array.size_replicate];exact fit i m) size
  refine Eq.trans (List.map_congr_left ?_) e
  intro i m
  rw [atEnd (by rw [lengthPlace];exact fit i m),place,List.reverse_reverse,Array.getElem?_toList]

end RCompress.Adler.Recover
