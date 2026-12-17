import RCompress.Algorithms.Reservation.PowerMarginal
import RCompress.Algorithms.Reservation.LinearPrices

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

structure Adjacent (v i j : Nat) : Prop where
  left : i ∈ positions v
  right : j ∈ positions v
  lt : i < j
  consecutive : ∀ k, i < k → k < j → k ∉ positions v

variable {v i j : Nat}

theorem following (near : Adjacent v i j) :
    index v (i+1) = index v j := by
  obtain ⟨left,right,lt,no⟩ := near
  rw [positionsEq] at left right
  have hi := (Trade.selected.mp right).1
  have live : i+1 < depth twice v := by omega
  obtain ⟨k,mem,same⟩ := canonical live
  have jump := (qualified twice v (i+1)).2
  rw [same,(Trade.selected.mp mem).2] at jump
  have lower := Trade.monotone twice v (show i+1 ≤ j from lt)
  have upper : k ≤ j := by
    apply Nat.le_of_not_gt
    intro more
    have := orderedParents right mem more
    rw [same] at lower
    omega
  have eq : k = j := by
    apply Nat.le_antisymm upper
    exact Nat.le_of_not_gt (fun low => no k (by omega) low (by rwa [positionsEq]))
  subst k
  rw [indexed live,indexed hi,same]

theorem adjacentPrice (near : Adjacent v i j) :
    (atIndex v j).writes = (atIndex v i).writes + (2^(i+1)-1) ∧
    (atIndex v j).excess+(j-i) = (atIndex v i).excess := by
  have a := near.left
  have b := near.right
  rw [positionsEq] at a b
  have lt := near.lt
  have live := (Trade.selected.mp a).1
  have high := (Trade.selected.mp b).1
  have step : i+1 < depth twice v := by omega
  have bit := (jumps step).mp
    ((representative live).mp a |>.resolve_left (by omega))
  have value := jumpPrice step bit
  rw [following near] at value
  have height : depth twice v ≤ v := (best binary v).1.1.height
  have price (x : Nat) : fee twice x = Inverse.Binary.price x := by
    rw [Levels.fee,original,Inverse.Binary.value]
  rw [price,price] at value
  have pos := Nat.two_pow_pos i
  dsimp only [atIndex]
  omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
