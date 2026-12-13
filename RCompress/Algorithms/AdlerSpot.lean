import RCompress.Algorithms.AdlerReset

namespace RCompress.Adler.Recover

/-- A position counts from zero at the last byte. -/
def spot (h : Bytes) (j : Nat) := h.length-1-j
def peek (h : Bytes) (j : Nat) := h[spot h j]?.getD 0
def put (h : Bytes) (j : Nat) (b : UInt8) := h.set (spot h j) b
def zeroAt (h : Bytes) (j : Nat) := put h j 0

variable {h : Bytes} {j i : Nat} {b : UInt8}

@[simp] theorem put_size : (put h j b).length = h.length := List.length_set
@[simp] theorem zero_size : (zeroAt h j).length = h.length := List.length_set

theorem atEnd (known : j < h.length) : peek h j = h.reverse[j]?.getD 0 := by
  rw [List.getElem?_reverse known,peek,spot]

theorem different (here : i < h.length) (there : j < h.length) (ne : i ≠ j) :
    peek (put h i b) j = peek h j := by
  simp only [peek,spot,put_size]
  rw [put,List.getElem?_set_ne (by unfold spot;omega)]

theorem returned (known : j < h.length) :
    put (zeroAt h j) j (peek h j) = h := by
  have small : spot h j < h.length := by unfold spot;omega
  have same : spot (zeroAt h j) j = spot h j := by simp [spot]
  rw [put,same,zeroAt,put,List.set_set,peek,List.getElem?_eq_getElem small]
  exact List.set_getElem_self _

def addend (j : Nat) (b : UInt8) := Pair.mk b.toNat ((j+1)*b.toNat)
def plus (x y : Pair) := Pair.mk (x.a+y.a) (x.b+y.b)

theorem point (known : j < h.length) :
    raw start h = plus (raw start (zeroAt h j)) (addend j (peek h j)) := by
  let k := spot h j
  have low : k < h.length := by unfold k spot;omega
  let xs := h.take k
  let ys := h.drop (k+1)
  have len : ys.length = j := by rw [show ys = h.drop (k+1) from rfl,List.length_drop];unfold k spot;omega
  have replace (v : UInt8) : put h j v = xs++v::ys := by
    rw [put,List.set_eq_take_append_cons_drop,ite_eq_left low]
  have whole : h = xs++peek h j::ys := by
    have eq := List.take_append_drop k h
    rw [List.drop_eq_getElem_cons low] at eq
    rw [peek,List.getElem?_eq_getElem low]
    exact eq.symm
  conv => lhs;arg 2;rw [whole]
  rw [zeroAt,replace,raw_append,raw_append]
  have one (s : Pair) (b : UInt8) : raw s (b::ys) = combine (add s b) (raw zero ys) ys.length :=
    combine_raw (add s b) ys
  rw [one,one,len]
  simp only [plus,addend,combine,add,UInt8.toNat_zero]
  congr 1 <;> grind

end RCompress.Adler.Recover
