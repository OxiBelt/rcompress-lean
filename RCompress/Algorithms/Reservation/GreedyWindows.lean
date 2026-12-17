import RCompress.Algorithms.Reservation.KnownHorizon
import RCompress.Algorithms.Reservation.BinaryPrice

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

def doubleBill (v : Nat) := v + 2^((v+1).log2+1) - 2*((v+1).log2+1)

theorem control (v : Nat) :
    let xs := Joint.schedule 2 3 1 v
    Robust (fixed 2 3 4) v xs (v-(v+1).log2) ∧
    xs.sum = doubleBill v ∧ xs.length = (v+1).log2 := by
  have eq : emit twice v = Joint.schedule 2 3 1 v := sameRule v 0 v []
  rw [← eq]
  have bounds := minimax v
  refine ⟨bounds.1,?_,bounds.2⟩
  have closed := price v
  unfold doubleBill
  dsimp only at closed
  omega

theorem deflatePrices :
    doubleBill 32768 = 98272 ∧ Inverse.Binary.price 32768 = 65520 ∧
    32768-(32768+1 : Nat).log2 = 32753 := by decide

end Levels

end Regret

end RCompress.LZ.Reservation
