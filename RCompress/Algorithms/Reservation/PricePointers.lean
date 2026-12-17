import RCompress.Algorithms.Reservation.OptimalEntry

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

def fee (t : Table) (i : Nat) := (row t i).spent

variable {p : Budget} {t : Table} {i j : Nat}

theorem before (ok : Correct p t) (lt : i < j) (hi : j < t.size) :
    fee t i < fee t j := by
  unfold fee
  have := ordered ok lt hi
  omega

theorem orderIff (ok : Correct p t) (hi : i < t.size) (hj : j < t.size) :
    fee t i ≤ fee t j ↔ i ≤ j := by
  constructor
  · intro cmp
    exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (before ok lt hi) cmp)
  · intro cmp
    rcases Nat.eq_or_lt_of_le cmp with eq|lt
    · rw [eq];exact Nat.le_refl _
    · exact Nat.le_of_lt (before ok lt hj)

theorem link (ok : Correct p t) (hi : i < t.size) :
    (row t i).parent ≤ i ∧ fee t i = i + fee t (row t i).parent := by
  obtain ⟨xs,best,cell⟩ := ok _ hi
  cases xs with
  | nil =>
    have z : 0 = i := best.1.1.last
    subst i
    unfold fee
    rw [cell]
    change 0 ≤ 0 ∧ 0 = 0+(row t 0).spent
    rw [cell]
    exact ⟨Nat.le_refl _,rfl⟩
  | cons y ys =>
    have eq : y = i := best.1.1.last
    subst y
    have prior := (prior best.1).2.1
    have tail := exactEntry ok (Nat.lt_trans prior hi) (parentBest best)
    unfold fee
    rw [cell]
    change top ys ≤ i ∧ (i::ys).sum = i+(row t (top ys)).spent
    rw [tail,List.sum_cons]
    exact ⟨Nat.le_of_lt prior,rfl⟩

theorem uniqueLink (ok : Correct p t) (hi : i < t.size) (hj : j < t.size) :
    fee t j = fee t i-i ↔ j = (row t i).parent := by
  have ⟨le,price⟩ := link ok hi
  have good := Nat.lt_of_le_of_lt le hi
  rw [price,Nat.add_sub_cancel_left]
  exact ⟨fun eq => Nat.le_antisymm ((orderIff ok hj good).mp (Nat.le_of_eq eq))
    ((orderIff ok good hj).mp (Nat.le_of_eq eq.symm)),fun eq => by rw [eq]⟩

end Marks

end RCompress.LZ.Reservation
