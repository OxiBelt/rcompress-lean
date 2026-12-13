import RCompress.Core.GrowingRing

namespace RCompress.LZ.Ring

/-- The specification of one in-bounds slice replacement uses a
    byte-array primitive. Only the inserted interval is charged. -/
def paste (dst : Array UInt8) (pos : Nat) (src : Array UInt8) :=
  (ByteArray.copySlice ⟨src⟩ 0 ⟨dst⟩ pos src.size).data

theorem paste_list (dst : Array UInt8) (i : Nat) (src : Array UInt8) :
    (paste dst i src).toList =
      dst.toList.take i ++ src.toList ++ dst.toList.drop (i+src.size) := by
  simp only [paste,ByteArray.copySlice,Array.toList_append,Array.toList_extract,
    List.extract_eq_take_drop,Nat.sub_zero,Nat.zero_add,Nat.min_self,List.drop_zero]
  rw [List.take_of_length_le (by simp : src.toList.length ≤ src.size)]
  rw [List.take_of_length_le (by simp : (dst.toList.drop (i+src.size)).length ≤
    dst.size-(i+src.size))]

theorem paste_size {dst : Array UInt8} {i : Nat} {src : Array UInt8}
    (fit : i+src.size ≤ dst.size) : (paste dst i src).size = dst.size := by
  have len := congrArg List.length (paste_list dst i src)
  simp only [List.length_append,List.length_take,List.length_drop,Array.length_toList] at len
  omega

theorem snoc {dst : Array UInt8} {i : Nat} {src : Array UInt8}
    (fit : i+src.size < dst.size) (x : UInt8) :
    (paste dst i src).setIfInBounds (i+src.size) x = paste dst i (src.push x) := by
  have len : (dst.toList.take i ++ src.toList).length = i+src.size := by
    simp [Nat.min_eq_left (by omega : i ≤ dst.size)]
  have inside : i+src.size < dst.toList.length := by simpa
  rw [← Array.toList_inj,Array.toList_setIfInBounds,paste_list,paste_list,
    List.set_append_right _ _ (Nat.le_of_eq len),len,Nat.sub_self,Array.toList_push,
    Array.size_push,List.drop_eq_getElem_cons inside]
  simp [List.append_assoc,Nat.add_assoc]

def place (s : Ring) (data : Array UInt8) : Ring :=
  let pos := s.cursor+data.size
  let i := if pos < s.cells.size then pos else 0
  ⟨paste s.cells s.cursor data,i,min s.cells.size (s.used+data.size)⟩

variable {s : Ring} {xs : Array UInt8}

theorem place_eq (pos : s.cursor < s.cells.size) (used : s.used ≤ s.cells.size)
    (fit : s.cursor+xs.size ≤ s.cells.size) : s.place xs = s.load xs.toList := by
  have backwards (ys : Bytes) (room : s.cursor+ys.length ≤ s.cells.size) :
      s.place ys.reverse.toArray = s.load ys.reverse := by
    induction ys with
    | nil =>
      have empty : paste s.cells s.cursor #[] = s.cells := by
        rw [← Array.toList_inj,paste_list];simp
      simp [place,empty,pos,Nat.min_eq_right used,load]
    | cons x ys ih =>
      rw [List.length_cons] at room
      have small : s.cursor+ys.reverse.toArray.size < s.cells.size := by simp;omega
      have comp := ih (by omega)
      rw [List.reverse_cons,show (ys.reverse ++ [x]).toArray = ys.reverse.toArray.push x by
        rw [← Array.toList_inj];simp]
      rw [load] at comp
      rw [load,List.foldl_append,List.foldl_cons,List.foldl_nil,← comp]
      change place s (ys.reverse.toArray.push x) = (s.place ys.reverse.toArray).put x
      simp only [place,put,ite_eq_left small,paste_size (Nat.le_of_lt small),
        Array.size_push,next,snoc small]
      congr 1
      omega
  simpa using backwards xs.toList.reverse (by simpa)

end RCompress.LZ.Ring
