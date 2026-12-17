import RCompress.Algorithms.Reservation.WordDistance
import RCompress.Algorithms.Reservation.PriceSet

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

variable {p : Budget} {b : Words} {t : Table} {i j : Nat}

theorem zeroFee (ok : Correct p t) (nonempty : 0 < t.size) : fee t 0 = 0 := by
  rw [fee,exactEntry ok nonempty (origin p)]
  rfl

theorem recoverIndex (ok : Correct p t) (image : Image t b) (inside : i < t.size) :
    rank b (fee t i) = i := by
  induction i with
  | zero => rw [zeroFee ok inside];rfl
  | succ i ih =>
    have left := ih (by omega)
    have lt := before ok (Nat.lt_succ_self i) inside
    have gap := oneGap lt (setAt image (by omega : i < t.size))
      (fun _ lo hi => clear ok image inside lo hi)
    have rankStep := advanceRank b (fee t i) (fee t i.succ-fee t i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt lt),gap,left] at rankStep
    exact rankStep

theorem countDistance (ok : Correct p t) (image : Image t b) (inside : i < t.size)
    (le : j ≤ i) :
    hits b (fee t j) (fee t i-fee t j) = i-j := by
  have small := Nat.lt_of_le_of_lt le inside
  have low := (orderIff ok small inside).mpr le
  have diff := advanceRank b (fee t j) (fee t i-fee t j)
  rw [Nat.add_sub_of_le low,recoverIndex ok image inside,recoverIndex ok image small] at diff
  omega

theorem distance (ok : Correct p t) (image : Image t b) (inside : i < t.size) :
    hits b (fee t i-i) i = i-(row t i).parent := by
  have ⟨le,price⟩ := link ok inside
  have gap := countDistance ok image inside le
  rw [price,Nat.add_sub_cancel] at gap
  rw [price,Nat.add_sub_cancel_left]
  exact gap

end Marks

end RCompress.LZ.Reservation
