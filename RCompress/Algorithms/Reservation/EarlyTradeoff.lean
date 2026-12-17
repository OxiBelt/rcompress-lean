import RCompress.Algorithms.Reservation.MinimaxCharacterization
import RCompress.Algorithms.Reservation.MinimaxWindows
import RCompress.Algorithms.Reservation.SafeInversion
import RCompress.Algorithms.Reservation.LargestStep

namespace RCompress.LZ.Reservation

namespace Regret

theorem strictExample :
    Best (fixed 2 3 4) 3 [3,1] ∧ loss (fixed 2 3 4) 3 [3,1] = 2 ∧
    Robust (fixed 2 3 4) 3 [3,2] 1 := by
  rw [← correct,robust,equality]
  decide

theorem smaller (v : Nat) (tiny : v < 3) :
    solve (fixed 2 3 4) v = oracle (fixed 2 3 4) v := by
  rw [equality]
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl|rfl|rfl <;> decide

theorem strictTrade {p : Budget} {v : Nat} {xs ys : List Nat}
    (a : Best p v xs) (b : Winner p v ys) (diff : xs ≠ ys) :
    xs.sum < ys.sum ∧ loss p v ys < loss p v xs := by
  have worse : xs.sum < ys.sum := by
    apply Nat.lt_of_not_ge
    intro le
    exact diff (Reservation.unique a ⟨b.1,fun zs valid => Nat.le_trans le (a.2 zs valid)⟩)
  have score := b.2 xs a.1
  exact ⟨worse,Nat.lt_of_not_ge (fun le => Nat.not_le_of_gt worse (score.2 le))⟩

end Regret

end RCompress.LZ.Reservation
