import RCompress.Algorithms.Reservation.RepeatedGain
import RCompress.Algorithms.Reservation.Adjoints

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

theorem multiple (s : Shape) (k x : Nat) : gain s (up s k x) = k+gain s x := by
  induction k with
  | zero => simp [up]
  | succ k ih => rw [up,hit,ih];omega

theorem image (s : Shape) (k x : Nat) :
    k+1 ≤ gain s x ↔ ∃ y, x = up s k y := by
  induction k generalizing x with
  | zero => exact iff_of_true (limits s x).1 ⟨x,rfl⟩
  | succ k ih =>
    rw [gainIff]
    constructor
    · rintro ⟨j,eq,low⟩
      obtain ⟨y,rfl⟩ := (ih j).mp low
      exact ⟨y,eq⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,rfl,(ih _).mpr ⟨y,rfl⟩⟩

theorem fixedPoint (s : Shape) (k x : Nat) :
    k+1 ≤ gain s x ↔ up s k (down s k x) = x := by
  rw [image]
  constructor
  · rintro ⟨y,rfl⟩
    rw [restore]
  · intro eq
    exact ⟨_,eq.symm⟩

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
