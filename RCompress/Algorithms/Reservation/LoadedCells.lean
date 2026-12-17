import RCompress.Core.Ring

namespace RCompress.LZ.Reservation.Compact

theorem size (s : Ring) (xs : Bytes) : (s.load xs).cells.size = s.cells.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change ((s.put x).load xs).cells.size = _
    rw [ih,Ring.put,Array.size_setIfInBounds]

theorem occupancy (s : Ring) (xs : Bytes) (bound : s.used ≤ s.cells.size) :
    (s.load xs).used = min s.cells.size (s.used+xs.length) := by
  induction xs generalizing s with
  | nil => exact (Nat.min_eq_right bound).symm
  | cons x xs ih =>
    change ((s.put x).load xs).used = _
    rw [ih _ (by simp only [Ring.put,Array.size_setIfInBounds];omega)]
    simp only [Ring.put,Array.size_setIfInBounds,List.length_cons]
    omega

theorem validAfter (s : Ring) {xs : Bytes} (nonempty : xs ≠ []) :
    (s.load xs).used ≤ s.cells.size ∧ (s.load xs).cursor < max 1 s.cells.size := by
  have last (a : Ring) (b : UInt8) :
      (a.put b).used ≤ a.cells.size ∧ (a.put b).cursor < max 1 a.cells.size := by
    simp only [Ring.put,Ring.next]
    split <;> omega
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    by_cases z : xs = []
    · subst xs;exact last s x
    · have fit := ih (s.put x) z
      rw [show (s.put x).cells.size = s.cells.size by simp [Ring.put]] at fit
      exact fit

/-- Occupancy does not affect either the data update or the next address. -/
theorem unused {s t : Ring} (cells : s.cells = t.cells) (pos : s.cursor = t.cursor)
    (xs : Bytes) : (s.load xs).cells = (t.load xs).cells ∧ (s.load xs).cursor = (t.load xs).cursor := by
  induction xs generalizing s t with
  | nil => exact ⟨cells,pos⟩
  | cons x xs ih =>
    exact ih (s := s.put x) (t := t.put x)
      (by simp only [Ring.put,cells,pos]) (by simp only [Ring.put,cells,pos])

end RCompress.LZ.Reservation.Compact
