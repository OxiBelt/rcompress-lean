import RCompress.Formats.Zstd.Huffman.Alternating.PriceWitnesses

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def charge (m : Nat) (x : Int) := (putBound (m+1) (x+1).toNat).length

theorem charge_eq (m : Nat) (x : Int) :
    charge m x = (m+1).log2 + if (x+1).toNat < cutoff (m+1) then 0 else 1 := by
  simp only [charge,putBound]
  split <;> first | simp | (split <;> simp)

theorem spreadOne (m : Nat) (x y : Int) : charge m x ≤ charge m y + 1 := by
  rw [charge_eq,charge_eq];split <;> split <;> omega

theorem required {m : Nat} (pos : 0 < m) (x : Int) : 0 < charge m x := by
  have le : 1 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  rw [charge_eq];omega

theorem rarePrice (m : Nat) : charge m (-1) = (m+2).log2 := by
  have eq := (thresholds (m := m+1) (by omega)).2.2.2
  unfold half at eq
  rw [charge_eq,show ((-1 : Int)+1).toNat = 0 by rfl]
  split
  next small =>
    have strict : (m+2).log2 < (m+1).log2+1 := by
      apply (Nat.log2_lt (by omega)).mpr
      rw [Nat.pow_succ]
      omega
    have low : (m+1).log2 ≤ (m+2).log2 :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    omega
  next full =>
    have endEq : m+2 = 2^((m+1).log2+1) := by rw [Nat.pow_succ];omega
    exact ((congrArg Nat.log2 endEq).trans Nat.log2_two_pow).symm

theorem rareMono {m n : Nat} (le : m ≤ n) : charge m (-1) ≤ charge n (-1) := by
  rw [rarePrice,rarePrice]
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

end RCompress.Zstd.Huffman.Reduction
