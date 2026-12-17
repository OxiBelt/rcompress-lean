import RCompress.Algorithms.Reservation.EfficientCount
import RCompress.Algorithms.Reservation.ProfileSize
import RCompress.Algorithms.Reservation.BinaryPrice

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def cardinality (v : Nat) :=
  if v = 0 then 1 else (v+1).log2+1+(v+1)%2-Inverse.Binary.ones (v+1)

theorem pop (v : Nat) (live : 0 < v) :
    Inverse.Binary.ones (v+1) = middle v + 1 + (v+1)%2 := by
  have pos := positiveDepth twice live
  rw [Levels.count] at pos
  have last := Nat.testBit_log2 (show v+1 ≠ 0 by omega)
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (v+1).log2 ≠ 0)
  rw [eq] at last
  rw [Inverse.Binary.ones,List.range_succ_eq_map,List.countP_cons,List.countP_map,
    eq,List.range_succ,List.countP_append,List.countP_singleton,middle,eq,
    Nat.succ_sub_one,Nat.testBit_zero]
  simp only [Function.comp_def,last,↓reduceIte,decide_eq_true_eq]
  have eqCount : (List.range k).countP (fun i => (v+1).testBit i.succ) =
      (List.range k).countP (fun i => (v+1).testBit (i+1)) := rfl
  split <;> omega

theorem exactSize (v : Nat) :
    (Trade.frontier twice v).length = cardinality v := by
  rw [Trade.frontier,cardinality]
  split
  next => rfl
  next ne =>
    have pos : 0 < v := by omega
    have part := inner v pos
    rw [List.length_map,← positionsEq,pop v pos]
    omega

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
