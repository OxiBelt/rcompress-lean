import RCompress.Algorithms.Reservation.JumpImages

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

/-- Round the cheapest memory predecessor upward to the first
    price jump of at least k+1. -/
def pivot (s : Shape) (v k : Nat) :=
  up s k (down s (k+1) v)

theorem qualified (s : Shape) (v k : Nat) :
    s.parent v ≤ pivot s v k ∧ k+1 ≤ gain s (pivot s v k) := by
  rw [pivot,down]
  exact ⟨(inverse s k _ _).mp (Nat.le_refl _),(image s k _).mpr ⟨_,rfl⟩⟩

theorem earliest (s : Shape) {v k x : Nat} (room : s.parent v ≤ x)
    (jump : k+1 ≤ gain s x) : pivot s v k ≤ x := by
  obtain ⟨y,rfl⟩ := (image s k _).mp jump
  exact monotoneUp s k ((inverse s k _ _).mpr room)

theorem monotone (s : Shape) (v : Nat) {i j : Nat} (le : i ≤ j) :
    pivot s v i ≤ pivot s v j := by
  have ⟨room,price⟩ := qualified s v j
  exact earliest s room (by omega)

theorem first (s : Shape) (v : Nat) : pivot s v 0 = s.parent v := rfl

theorem plateau (s : Shape) (v : Nat) {i j : Nat} (le : i ≤ j) :
    pivot s v i = pivot s v j ↔ j+1 ≤ gain s (pivot s v i) := by
  constructor
  · intro same
    rw [same]
    exact (qualified ..).2
  · intro hit
    exact Nat.le_antisymm (monotone s v le) (earliest s (qualified s v i).1 hit)

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
