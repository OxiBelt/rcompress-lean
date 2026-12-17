import RCompress.Algorithms.Reservation.PriceRank

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

structure Pointer where
  index : Nat
  cost : Nat
  reads : Nat
  deriving Repr, DecidableEq

/-- For a node at i, inspect exactly the i bits immediately
    preceding its price. The node's own marker is excluded. -/
def back (b : Words) (s : Pointer) : Pointer :=
  let cost := s.cost-s.index
  let (gap,charged) := tally b cost 0 s.reads s.index
  ⟨s.index-gap,cost,charged⟩

variable {p : Budget} {t : Table} {b : Words} {i n : Nat}

theorem oneStep (ok : Correct p t) (image : Image t b) (inside : i < t.size) :
    back b ⟨i,fee t i,n⟩ =
      ⟨(row t i).parent,fee t (row t i).parent,n+i⟩ := by
  simp only [back,tallyEq,distance ok image inside,Nat.zero_add]
  have ⟨le,eq⟩ := link ok inside
  congr 1 <;> omega

theorem conserve (ok : Correct p t) (image : Image t b) (inside : i < t.size) :
    let s := back b ⟨i,fee t i,n⟩
    s.cost + s.reads = fee t i + n ∧ (0 < i → s.index < i) := by
  rw [oneStep ok image inside]
  have ⟨_,eq⟩ := link ok inside
  exact ⟨by dsimp only;omega,(prices ok inside).2⟩

end Marks

end RCompress.LZ.Reservation
