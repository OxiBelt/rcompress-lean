import RCompress.Formats.Brotli.Snapshots.Order.SummaryCharges

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

theorem dominates {len m d : Nat} (many : 3 ≤ m) (size : 8*m+1 ≤ len) (log : d < m) :
    len + (m+1)*(3*d+1) + 2*m*m < m*len := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le many
  have hi := Nat.mul_le_mul_left (3+k+1) (show 3*d+1 ≤ 3*(2+k)+1 by omega)
  have lo := Nat.mul_le_mul_left (2+k) size
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at hi lo ⊢
  rw [Nat.mul_left_comm k 3 k] at hi
  rw [Nat.mul_left_comm k 8 k] at lo
  omega

theorem large {len : Nat} (n : 25 ≤ len) :
    (rollingCost len).traffic < (plainCost len).traffic := by
  let m := budget len
  have large : 3 ≤ m := by unfold m budget;omega
  have size : 8*m+1 ≤ len := by unfold m budget;omega
  have d := logBound m (by omega)
  have le := (range len).2
  have bound : requests len ≤ 2*m*m :=
    Nat.le_trans le (Nat.mul_le_mul_left _ (bitsBound m))
  rw [compact,initialGroups (by omega)]
  change len + (m+1)*(3*m.log2+1) + requests len < m*len
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left bound _) (dominates large size d)

theorem crossover (len : Nat) :
    (rollingCost len).traffic < (plainCost len).traffic ↔ 18 ≤ len := by
  by_cases big : 25 ≤ len
  · exact ⟨fun _ => by omega,fun _ => large big⟩
  · have small : ∀ i : Fin 25,
        (rollingCost i.val).traffic < (plainCost i.val).traffic ↔ 18 ≤ i.val := by decide +kernel
    exact small ⟨len,by omega⟩

theorem boundary :
    (plainCost 16).traffic < (rollingCost 16).traffic ∧
    (plainCost 17).traffic = (rollingCost 17).traffic ∧
    (plainCost 18).traffic > (rollingCost 18).traffic := by decide +kernel

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
