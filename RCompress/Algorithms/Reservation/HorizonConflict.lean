import RCompress.Algorithms.Reservation.StablePrefix
import RCompress.Algorithms.Reservation.OracleMinimum

namespace RCompress.LZ.Reservation

namespace Plan

theorem clipAgain {n m : Nat} (le : n ≤ m) (xs : List Nat) :
    clip n (clip m xs) = clip n xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [clip]
    by_cases hit : m ≤ top xs
    · rw [ite_eq_left hit,ih,clip,ite_eq_left (Nat.le_trans le hit)]
    · rw [ite_eq_right hit]
      rfl

def Simultaneous (p : Budget) (v : Nat) :=
  ∃ xs, ∀ n, n ≤ v → Best p n (clip n xs)

theorem horizonConflict (v : Nat) : Simultaneous (fixed 2 3 4) v ↔ v ≤ 2 := by
  constructor
  · rintro ⟨path,optimal⟩
    apply Nat.le_of_not_gt
    intro longer
    have two := unique (optimal 2 (by omega))
      (show Best (fixed 2 3 4) 2 [2] from correct.mp (by decide))
    have three := unique (optimal 3 longer)
      (show Best (fixed 2 3 4) 3 [3,1] from correct.mp (by decide))
    have wrong := clipAgain (by decide : 2 ≤ 3) path
    rw [three,two] at wrong
    contradiction
  · intro small
    refine ⟨[2],?_⟩
    intro n le
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl|rfl|rfl <;> apply correct.mp <;> decide

end Plan

end RCompress.LZ.Reservation
