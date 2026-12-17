import RCompress.Formats.Brotli.Segmentation.JointExecution

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

/-- One independent task per possible leader. A nonleader owns
    no output and issues no fragment read. -/
def cell (op : Rewrite) (every first : Bool) (data : Array UInt8) (mark : Array Bool)
    (j : Nat) : Bytes :=
  if mark[j]? = some true then emit op every (first && decide (j = 0)) (fragment op data j)
  else []

def localCell (op : Rewrite) (every first : Bool) (xs : Bytes) (j : Nat) :=
  cell op every first xs.toArray (flags op 0 xs).toArray j

theorem localEq (op : Rewrite) (every first : Bool) (xs : Bytes) (j : Nat) :
    localCell op every first xs j =
      if (flags op 0 xs)[j]? = some true then
        emit op every (first && decide (j = 0))
          ((xs.drop j).take (amount op (xs.drop j))) else [] := by
  simp only [localCell,cell,List.getElem?_toArray,source]

theorem entry {op : Rewrite} {p rest : Bytes} (ok : Piece op p rest)
    (every first : Bool) :
    localCell op every first (p++rest) 0 = emit op every first p := by
  rw [localEq,framed ok.size ok.final]
  have head : (markers p++flags op 0 rest)[0]? = some true := rfl
  rw [ite_eq_left head,List.drop_zero,ok.slice.1]
  simp

theorem nonLeader {op : Rewrite} {p rest : Bytes} (ok : Piece op p rest)
    (every first : Bool) {j : Nat} (inside : j+1 < p.length) :
    localCell op every first (p++rest) (j+1) = [] := by
  have h := atStart ok.size inside (flags op 0 rest)
  rw [localEq,framed ok.size ok.final,ite_eq_right (h.closest _ (by omega) (Nat.le_refl _))]

theorem later {op : Rewrite} {p rest : Bytes} (ok : Piece op p rest)
    (every first : Bool) (j : Nat) :
    localCell op every first (p++rest) (p.length+j) = localCell op every false rest j := by
  have pos := List.length_pos_iff.mpr ok.size.1
  rw [localEq,localEq,framed ok.size ok.final,
    List.getElem?_append_right (by rw [markerSize ok.size.1];omega),
    markerSize ok.size.1,Nat.add_sub_cancel_left,← List.drop_drop,List.drop_left,
    decide_eq_false (by omega : ¬ p.length+j=0),
    Bool.and_false,Bool.false_and]

end Pieces

end Lane

end RCompress.Brotli.Segment
