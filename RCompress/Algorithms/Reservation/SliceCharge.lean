import RCompress.Algorithms.Reservation.CarryWord

namespace RCompress.LZ.Reservation

namespace Marks

namespace Wide

variable {b : Words} {high n : Nat} {l : Latch}

theorem billing (live : 0 < n) (inside : n ≤ high) (b : Words) (l : Latch) :
    let low := high-width high n
    let next := fetch b high l
    next.loads+low/64 = l.loads+high/64 ∧ next.counts = l.counts+1 := by
  have eq := (fitsChunk live inside).2.2.2.1
  dsimp only [fetch]
  split <;> dsimp only <;> omega

theorem charges (live : 0 < n) (inside : n ≤ high) :
    blocks high n + (high-n)/64 =
      high/64 + if high%64 = 0 then 0 else 1 := by
  rw [blocks,ite_eq_right (by omega)]
  split <;> omega

theorem disjoint (b : Words) (live : 0 < n) (inside : n ≤ high) :
    let k := width high n
    hits b (high-n) n = hits b (high-n) (n-k) + hits b (high-k) k := by
  intro k
  have le : k ≤ n := (fitsChunk live inside).2.1
  have join := Marks.add b (high-n) (n-k) k
  rwa [Nat.sub_add_cancel le,show high-n+(n-k) = high-k by omega] at join

end Wide

end Marks

end RCompress.LZ.Reservation
