import RCompress.Algorithms.Checkpoint.LivePositions
import RCompress.Algorithms.Credit.SpanCapsule

namespace RCompress.LZ.Checkpoint
open Credit

def key (n r : Nat) (ts : List Token) (h : Bytes) :=
  collect (addresses n r ts) h.reverse.toArray

variable {p : Limits} {h g x : Bytes} {ts : List Token} {n r k : Nat}

theorem keySize (n r : Nat) (ts : List Token) (h : Bytes) :
    (key n r ts h).length = (addresses n r ts).length := by simp [key,collect]

theorem visible (a : min h.length r = k) (b : min g.length r = k) :
    retain r h = retain r g ↔ Agree (· < k) h g := by
  have first : h.length-(h.length-r) = k := by omega
  have second : g.length-(g.length-r) = k := by omega
  rw [← List.reverse_inj,retain,retain,List.reverse_drop,List.reverse_drop,first,second]
  constructor
  · intro eq i mem
    have q := congrArg (fun t : Bytes => t[i]?) eq
    simpa [List.getElem?_take,mem] using q
  · intro eq
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take,List.getElem?_take]
    split
    · exact eq _ ‹_›
    · rfl

theorem equalKeys (a : span n r ts ≤ h.length) (b : span n r ts ≤ g.length) :
    key n r ts h = key n r ts g ↔ Agree (fun i => i ∈ addresses n r ts) h g := by
  simp only [key,collect,List.map_inj_left,List.getElem?_toArray,Agree]
  constructor
  · intro eq j mem
    have inside := limit mem
    have l : j < h.reverse.length := by rw [List.length_reverse];omega
    have u : j < g.reverse.length := by rw [List.length_reverse];omega
    have hit := eq _ mem
    rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem u] at hit ⊢
    exact congrArg some hit
  · intro eq j mem
    rw [eq j mem]

theorem classified (ok : Expands p h ts x) (r : Nat)
    (room : span h.length r ts ≤ g.length)
    (shape : min g.length (residual r ts) = live h.length r ts) :
    key h.length r ts h = key h.length r ts g ↔ observe p r h ts = observe p r g ts := by
  have enough := (possible.mp ⟨_,ok⟩).2.1
  have a : span h.length r ts ≤ h.length := by unfold span;omega
  have b : (Credit.bill ts).seed ≤ g.length := by unfold span at room;omega
  rw [equalKeys a room,required ok,and_iff_right b,visible (k := live h.length r ts) rfl shape]
  simp only [Agree,member]
  grind

end RCompress.LZ.Checkpoint
