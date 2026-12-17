import RCompress.Algorithms.Reservation.PriceGap
import RCompress.Algorithms.Reservation.FirstHit

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

/-- The first price is already known. Only a failed candidate needs
    a successor search, and only when another row is available. -/
def find (p : Budget) (b : Words) (y high i cost seen reads : Nat) : Nat → Answer × Nat
  | 0 => (⟨i,0,seen⟩,reads)
  | k+1 =>
    if y ≤ reach p i cost then (⟨i,cost,seen+1⟩,reads) else
      let next := jump b cost high reads
      find p b y high (i+1) next.1 (seen+1) next.2 k

variable {p : Budget} {t : Table} {b : Words} {i seen k : Nat}

theorem findEq (ok : Correct p t) (image : Image t b)
    (inside : i < t.size) (lim : i+k = t.size) :
    find p b t.size (last t) i (fee t i) seen (fee t i) k =
      (seek p t i seen k,spentThrough t (seek p t i seen k).index) := by
  induction k generalizing i seen with
  | zero => omega
  | succ k ih =>
    rw [find,seek]
    by_cases hit : t.size ≤ reach p i (fee t i)
    · have yes : t.size ≤ reach p i (row t i).spent := hit
      rw [ite_eq_left hit,ite_eq_left yes]
      change (_,fee t i) = (_,spentThrough t i)
      rw [spentInside inside]
      rfl
    · have bad : ¬t.size ≤ reach p i (row t i).spent := hit
      rw [ite_eq_right hit,ite_eq_right bad]
      cases k with
      | zero =>
        have final : i+1 = t.size := lim
        rw [toEnd final,find,seek]
        dsimp only [spentThrough]
        rw [show min (t.size-1) (i+1) = i by omega]
      | succ n =>
        have more : i+1 < t.size := by omega
        rw [metered ok image more]
        exact ih more (by omega)

end Marks

end RCompress.LZ.Reservation
