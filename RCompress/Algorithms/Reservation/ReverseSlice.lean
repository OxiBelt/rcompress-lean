import RCompress.Algorithms.Reservation.MaskedCounts
import RCompress.Algorithms.Reservation.SliceCharge

namespace RCompress.LZ.Reservation

namespace Marks

namespace Wide

structure Piece where
  low : Nat
  left : Nat
  count : Nat
  latch : Latch

def peel (b : Words) (high n : Nat) (l : Latch) : Piece :=
  let k := width high n
  let next := fetch b high l
  ⟨high-k,n-k,segment next.hot ((high-k)%64) k,next⟩

structure Cut (b : Words) (high n : Nat) (l : Latch) (z : Piece) : Prop where
  decreases : z.left < n
  inside : z.left ≤ z.low
  beginAt : z.low-z.left = high-n
  answer : hits b (high-n) n = hits b (high-n) z.left + z.count
  held : Holds b z.low z.latch
  budget : z.latch.loads+z.low/64 = l.loads+high/64
  cost : z.latch.counts+blocks z.low z.left = l.counts+blocks high n

theorem peelEq {b : Words} {high n : Nat} {l : Latch}
    (ok : Holds b high l) (live : 0 < n) (inside : n ≤ high) :
    Cut b high n l (peel b high n l) := by
  have ⟨pos,le,_⟩ := fitsChunk live inside
  have cost := billing live inside b l
  refine ⟨?_,?_,?_,?_,retain ok live inside,cost.1,?_⟩
  · dsimp only [peel];omega
  · dsimp only [peel];omega
  · dsimp only [peel];omega
  · dsimp only [peel]
    rw [current ok,exactSegment b live inside]
    exact disjoint b live inside
  · dsimp only [peel]
    rw [cost.2,splitCount live inside]
    omega

end Wide

end Marks

end RCompress.LZ.Reservation
