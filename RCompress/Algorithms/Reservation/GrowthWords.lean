import RCompress.Algorithms.Reservation.Reservation

namespace RCompress.LZ.Reservation

namespace Marks

abbrev Words := Array UInt64

def word (b : Words) (q : Nat) : UInt64 := b[q]?.getD 0

/-- Write one word, filling any gap with zeros. Used with increasing
    bit indices, so the modified cell is always the last word. -/
def put (b : Words) (q : Nat) (v : UInt64) : Words :=
  if h : q < b.size then b.set q v h
  else (b ++ Array.replicate (q-b.size) 0).push v

theorem sizePut (b : Words) (q : Nat) (v : UInt64) :
    (put b q v).size = max b.size (q+1) := by
  rw [put]
  split
  · rw [Array.size_set];omega
  · rw [Array.size_push,Array.size_append,Array.size_replicate];omega

theorem wordPut (b : Words) (q i : Nat) (v : UInt64) :
    word (put b q v) i = if q = i then v else word b i := by
  rw [word,word,put]
  split
  next hit =>
    rw [Array.getElem?_set]
    split <;> rfl
  next extend =>
    have size : (b ++ Array.replicate (q-b.size) 0).size = q := by
      rw [Array.size_append,Array.size_replicate];omega
    rw [Array.getElem?_push,size]
    by_cases eq : q = i
    · subst i;simp
    rw [ite_eq_right (Ne.symm eq),ite_eq_right eq,Array.getElem?_append]
    split
    · rfl
    next hi =>
      rw [Array.getElem?_replicate,Array.getElem?_eq_none (Nat.le_of_not_gt hi)]
      split <;> rfl

end Marks

end RCompress.LZ.Reservation
