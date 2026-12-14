import RCompress.Formats.Deflate.DetachPreview

namespace RCompress.Deflate.Detach
open LZ

def borrowed (b d n : Nat) := min n (d-b)
def leading (h : Bytes) (b d n : Nat) :=
  (h.drop (h.length-(d-b))).take n

variable {h g x : Bytes} {d n : Nat}

theorem head (ok : Copy (h++g) d x) (len : x.length = n) (use : g.length < d) :
    leading h g.length d n = x.take (borrowed g.length d n) := by
  have fit := ok.2.1
  rw [List.length_append] at fit
  apply List.ext_getElem?
  intro i
  by_cases live : i < borrowed g.length d n
  · unfold borrowed at live
    rw [leading,List.getElem?_take,List.getElem?_drop (xs := h)]
    simp only [borrowed,List.getElem?_take,show i < n by omega,live,↓reduceIte]
    rw [ok.2.2 _ (by omega),List.append_assoc,List.length_append,
      List.getElem?_append_left (by omega)]
    congr 1;omega
  · rw [List.getElem?_eq_none,List.getElem?_eq_none]
    · rw [List.length_take];omega
    · unfold borrowed at live
      rw [leading,List.length_take,List.length_drop];omega

theorem tail_start (ok : Copy (h++g) d x) (len : x.length = n) (use : g.length < d)
    (later : Bytes) :
    let e := borrowed g.length d n
    x.drop e = (g++x++later).take (n-e) := by
  intro e
  have fit := ok.2.1
  rw [List.length_append] at fit
  have cap : e = min n (d-g.length) := rfl
  apply List.ext_getElem?
  intro j
  by_cases low : j < n-e
  · have bound : j < (g++x).length := by rw [List.length_append];omega
    rw [List.getElem?_drop,ok.2.2 _ (by omega),List.length_append,List.append_assoc h g x,
      show h.length+g.length-d+(e+j) = h.length+j by omega,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_take,
      ite_eq_left low,List.getElem?_append_left bound]
  · rw [List.getElem?_eq_none (by rw [List.length_drop];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

end RCompress.Deflate.Detach
