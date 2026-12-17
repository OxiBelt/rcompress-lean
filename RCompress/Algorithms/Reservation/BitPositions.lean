import RCompress.Algorithms.Reservation.PivotChanges

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def positions (v : Nat) := (List.range (v+1).log2).filter (keep v)

theorem positionsEq (v : Nat) : positions v = cuts twice v := by
  rw [positions,← Levels.count,cuts]
  apply List.filter_congr
  intro k mem
  have live := List.mem_range.mp mem
  have eq := (exactKeep live).symm
  rw [Trade.selected,and_iff_right live] at eq
  exact Bool.eq_iff_iff.mpr (eq.trans (by simp))

theorem endKept {v : Nat} (live : 0 < v) :
    (v+1).log2-1 ∈ positions v := by
  have pos := positiveDepth twice live
  rw [Levels.count] at pos
  rw [positions,List.mem_filter,List.mem_range]
  exact ⟨by omega,by simp [keep,Nat.sub_add_cancel pos]⟩

def parents (v : Nat) := (positions v).map (index v)

theorem parentsEq (v : Nat) : parents v = (cuts twice v).map (Trade.pivot twice v) := by
  rw [parents,positionsEq]
  apply List.map_congr_left
  intro k mem
  exact indexed (Trade.selected.mp mem).1

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
