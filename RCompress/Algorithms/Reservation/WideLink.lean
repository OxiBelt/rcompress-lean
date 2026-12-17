import RCompress.Algorithms.Reservation.MergedSlices
import RCompress.Algorithms.Reservation.PriceRank

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Wide

structure Position where
  index : Nat
  price : Nat
  latch : Latch

def previous (b : Words) (x : Position) : Position :=
  let (delta,hold) := count b x.price x.index x.latch
  ⟨x.index-delta,x.price-x.index,hold⟩

variable {p : Budget} {b : Words} {t : Table} {i : Nat} {l : Latch}

theorem previousEq (ok : Correct p t) (image : Image t b) (inside : i < t.size)
    (live : 0 < i) (loaded : Holds b (fee t i) l) :
    let j := (row t i).parent
    let z := previous b ⟨i,fee t i,l⟩
    z.index = j ∧ z.price = fee t j ∧ Holds b (fee t j) z.latch ∧
      z.latch.loads + fee t j / 64 = l.loads + fee t i / 64 ∧
      z.latch.counts + fee t j / 64 = l.counts + fee t i / 64 +
        if fee t i % 64 = 0 then 0 else 1 := by
  have lt : i ≤ fee t i := (prices ok inside).1
  have ⟨le,bill⟩ := link ok inside
  have cost : fee t i-i = fee t (row t i).parent := by omega
  have detail := countEq loaded lt
  dsimp only at detail
  rw [distance ok image inside,cost] at detail
  have price := charges live lt
  rw [cost] at price
  dsimp only [previous]
  exact ⟨by omega,cost,detail.2.1,detail.2.2.1,by omega⟩

end Wide

end Marks

end RCompress.LZ.Reservation
