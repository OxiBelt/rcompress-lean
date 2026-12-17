import RCompress.Algorithms.Reservation.LoadedCells

namespace RCompress.LZ.Reservation.Compact

def turn (w i n : Nat) := if w = 0 then 0 else (i+n)%w

theorem move {w i : Nat} (valid : i < max 1 w) (n : Nat) :
    turn w (Ring.next w i) n = turn w i (n+1) := by
  unfold turn Ring.next
  by_cases z : w = 0
  · simp [z]
  rw [ite_eq_right z,ite_eq_right z]
  split
  · rw [show i+1+n = i+(n+1) by omega]
  · rw [show i+(n+1) = w+n by omega,Nat.zero_add,Nat.add_mod_left]

theorem cursor (s : Ring) (xs : Bytes) (ok : s.cursor < max 1 s.cells.size) :
    (s.load xs).cursor = turn s.cells.size s.cursor xs.length := by
  induction xs generalizing s with
  | nil =>
    change s.cursor = turn _ _ 0
    unfold turn
    split
    · omega
    · rw [Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  | cons b bs ih =>
    change ((s.put b).load bs).cursor = _
    rw [ih _ (by simp only [Ring.put,Ring.next,Array.size_setIfInBounds];split <;> omega)]
    simp only [Ring.put,Array.size_setIfInBounds,List.length_cons,move ok]

/-- Advance past a nonempty discarded prefix. Applying next once
    accounts even for an initially out-of-range cursor. -/
def jump (s : Ring) (n : Nat) : Ring :=
  ⟨s.cells,turn s.cells.size (Ring.next s.cells.size s.cursor) (n-1),0⟩

theorem skipped (s : Ring) {xs : Bytes} (pos : xs ≠ []) :
    (jump s xs.length).cursor = (s.load xs).cursor := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change _ = ((s.put x).load xs).cursor
    rw [cursor _ _ (by simp only [Ring.put,Ring.next,Array.size_setIfInBounds];split <;> omega)]
    simp [jump,Ring.put]

end RCompress.LZ.Reservation.Compact
