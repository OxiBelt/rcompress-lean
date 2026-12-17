import RCompress.Algorithms.Reservation.SuccessorBit
import RCompress.Algorithms.Reservation.PriceSet

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

def jump (b : Words) (cost high count : Nat) :=
  seekBit b (cost+1) count (high-cost)

def last (t : Table) := fee t (t.size-1)

def spentThrough (t : Table) (i : Nat) := fee t (min (t.size-1) i)

variable {p : Budget} {t : Table} {b : Words} {i : Nat}

theorem spentInside (lt : i < t.size) : spentThrough t i = fee t i := by
  rw [spentThrough,Nat.min_eq_right (by omega)]

theorem toNext (ok : Correct p t) (image : Image t b)
    (next : i+1 < t.size) (count : Nat) :
    jump b (fee t i) (last t) count =
      (fee t (i+1),count+(fee t (i+1)-fee t i)) := by
  have lt : fee t i < fee t (i+1) := before ok (Nat.lt_succ_self _) next
  have le : fee t (i+1) ≤ last t := (orderIff ok next (by omega)).mpr (by omega)
  rw [jump,← show fee t (i+1)+1-(fee t i+1) = fee t (i+1)-fee t i by omega]
  exact got (by omega) (by omega) (setAt image next)
    (fun _ lo hi => clear ok image next lo hi)

theorem toEnd (atLast : i+1 = t.size) (b : Words) (count : Nat) :
    jump b (fee t i) (last t) count = (fee t i+1,count) := by
  rw [jump,last,show t.size-1 = i by omega,Nat.sub_self,seekBit]

theorem metered (ok : Correct p t) (image : Image t b) (next : i+1 < t.size) :
    jump b (fee t i) (last t) (fee t i) = (fee t (i+1),fee t (i+1)) := by
  rw [toNext ok image next,Nat.add_sub_of_le
    (Nat.le_of_lt (before ok (Nat.lt_succ_self _) next))]

end Marks

end RCompress.LZ.Reservation
