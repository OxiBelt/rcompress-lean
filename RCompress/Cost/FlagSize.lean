import RCompress.Algorithms.FlagWrite
import RCompress.Cost.FlagEdits

namespace RCompress.Deflate.Splice.Patch
open Wire Align

variable {orig : Bytes} {xs ps : List Piece} {h : Bits}

structure Good (n : Nat) (e : Edit) : Prop where
  earlier : e.slot < e.stop
  fits : e.stop ≤ n
  endByte : n ≤ e.stop+1

def Edit.touched (n : Nat) (e : Edit) := 1+(n-e.stop)

theorem good (loc : Located orig xs h) : Good orig.length (render orig.toArray xs ps) := by
  have tail := loc.earlier
  have len := loc.size
  have size := loc.padding
  unfold padding at size
  rw [render,position,end_eq,compile,combine]
  split <;> constructor <;> simp only [mark,List.size_toArray] <;> omega

theorem edits (loc : Located orig xs h) (align : endAt 0 (xs++ps)%8 = 0) :
    let e := render orig.toArray xs ps
    e.touched orig.length = (changed orig (commit (xs++ps))).length := by
  intro e
  have count := exactCount loc align
  have len := loc.size
  have size := loc.padding
  have atEnd : (view orig.toArray (endAt 0 xs)).drop (endAt 0 xs%8) = h := (parts loc).2
  simp only [e,render,position,end_eq,compile,combine,atEnd,Edit.touched]
  split
  next agrees =>
    rw [mark,List.size_toArray]
    simp only [Nat.sub_self,Nat.add_zero]
    exact (count.1.mpr agrees).symm
  next no =>
    have ne : h ≠ [] := by
      intro eq
      apply no
      rw [eq];rfl
    have nz := List.length_pos_iff.mpr ne
    rw [mark,(count.2.mpr no)];dsimp only
    unfold padding at size;omega

theorem Edit.length {e : Edit} (ok : Good orig.length e) :
    (e.apply orig).length = e.stop + e.tail.length := by
  have ⟨a,b,_⟩ := ok
  simp only [Edit.apply,List.length_append,List.length_cons,List.length_take,List.length_drop]
  omega

theorem appended (loc : Located orig xs h) :
    let e := render orig.toArray xs ps
    e.stop + e.tail.length = (commit (xs++ps)).length := by
  intro e
  rw [← Edit.length (show Good orig.length e from good loc),rewrite loc]

end RCompress.Deflate.Splice.Patch
