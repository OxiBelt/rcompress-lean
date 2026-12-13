import RCompress.Core.RingPlace

namespace RCompress.LZ.Ring

def cyclic (s : Ring) (xs : Array UInt8) :=
  let space := s.cells.size-s.cursor
  if xs.size ≤ space then s.place xs
  else (s.place (xs.extract 0 space)).place (xs.extract space xs.size)

variable {s : Ring} {w : Nat} {h : Bytes} {xs : Array UInt8}

theorem cyclic_eq (pos : s.cursor < s.cells.size) (used : s.used ≤ s.cells.size)
    (fits : xs.size < s.cells.size) : s.cyclic xs = s.commit xs := by
  rw [cyclic,commit,ite_eq_right (Nat.not_le_of_lt fits),← Array.foldl_toList]
  split
  · exact place_eq pos used (by omega)
  next wrap =>
    let k := s.cells.size-s.cursor
    let a := xs.extract 0 k
    let b := xs.extract k xs.size
    have len : a.size = k := by simp [a,k];omega
    have remaining : b.size = xs.size-k := by simp [b]
    have full : s.cursor+a.size = s.cells.size := by unfold k at *;omega
    have count : (s.place a).cells.size = s.cells.size := paste_size (Nat.le_of_eq full)
    have start : (s.place a).cursor = 0 := by simp [place,full]
    have inside : (s.place a).cursor < (s.place a).cells.size := by omega
    have filled : (s.place a).used ≤ (s.place a).cells.size := by
      rw [count];exact Nat.min_le_left ..
    have joined : a.toList ++ b.toList = xs.toList := by
      unfold b;rw [clipped]
      simp [a,Array.toList_extract,List.extract_eq_take_drop]
    change (s.place a).place b = _
    rw [place_eq inside filled (by omega),place_eq pos used (Nat.le_of_eq full),
      load,load,← List.foldl_append,joined]

def bulk (s : Ring) (w : Nat) (xs : Array UInt8) :=
  if w ≤ xs.size then Ring.wrap (xs.extract (xs.size-w) xs.size)
  else if s.cells.size = w then s.cyclic xs
  else if s.cells.size+xs.size ≤ w then Ring.wrap (s.cells ++ xs)
  else Ring.wrap (s.cells.extract (s.cells.size+xs.size-w) s.cells.size ++ xs)

theorem bulk_eq (ok : s.Growing w h) (xs : Array UInt8) :
    s.bulk w xs = s.grow w xs := by
  rw [bulk,grow]
  split
  · rfl
  split
  next full =>
    have size := ok.1.capacity
    have pos := ok.1.cursor
    have used := ok.1.used
    exact cyclic_eq (by omega) (by omega) (by omega)
  next => rfl

theorem Growing.bulk (ok : s.Growing w h) (xs : Array UInt8) :
    (s.bulk w xs).Growing w (h++xs.toList) := by
  rw [bulk_eq ok];exact ok.extend xs

end RCompress.LZ.Ring
