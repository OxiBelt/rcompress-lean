import RCompress.Algorithms.Reservation.ErasedPrefix

namespace RCompress.LZ.Reservation.Compact

/-- Use an array fold with a nonzero start. The executable path
    creates neither a list of skipped bytes nor an extracted suffix. -/
def load (s : Ring) (xs : Array UInt8) :=
  let n := xs.size-s.cells.size
  if n = 0 then xs.foldl Ring.put s
  else xs.foldl Ring.put (jump s n) n xs.size

theorem startAt (s : Ring) (xs : Array UInt8) (n : Nat) :
    xs.foldl Ring.put s n xs.size = s.load (xs.toList.drop n) := by
  rw [Array.foldl_eq_foldl_extract,← Array.foldl_toList,Array.toList_extract,
    List.extract_eq_take_drop,List.take_of_length_le (by simp)]
  rfl

theorem loadEq (s : Ring) (xs : Array UInt8) : Compact.load s xs = xs.foldl Ring.put s := by
  have eq := compactEq s xs.toList
  simp only [compact,Array.length_toList] at eq
  rw [← Array.foldl_toList]
  change Compact.load s xs = s.load xs.toList
  rw [← eq]
  dsimp only [Compact.load]
  split
  · exact (Array.foldl_toList ..).symm
  · exact startAt ..

/-- Merely dropping the prefix leaves rotated cells. -/
theorem naive :
    let s := Ring.create 2
    let xs : Array UInt8 := #[10,11,12]
    xs.foldl Ring.put s ≠ xs.foldl Ring.put s 1 xs.size := by
  intro s xs equal
  have cursor := congrArg Ring.cursor equal
  exact (by decide : (1 : Nat) ≠ 0) cursor

end RCompress.LZ.Reservation.Compact
