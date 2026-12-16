import RCompress.Formats.Zstd.Huffman.Reduction.ReservedCounts

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem numeric {n x : Nat} {bs : Bits} (ok : BoundedField (n+1) x bs) :
    bs.length = charge n (FSE.frequency x) := by
  have value : (FSE.frequency x+1).toNat = x := by simp [FSE.frequency]
  rw [charge,value,((bounded_encoding (Nat.zero_lt_succ n)).mp ok).2]

def Floor (n : Nat) (ps : Distribution) (bits : Nat) :=
  let r := count ps
  r ≤ n ∧ r ≤ ps.length ∧ debt r ≤ bits ∧
    (r < n → r < ps.length ∧ debt r < bits)

theorem unavoidable {n : Nat} {ps : Distribution} {bs : Bits} (ok : Counts n ps bs) :
    Floor n ps bs.length := by
  induction ok with
  | done => simp [Floor,count,debt]
  | @nonzero m x a b tail pos ne code valid ih =>
    have mass := frequency_bound m x pos code.1 ne
    have fee := numeric code
    have paid := required pos (FSE.frequency x)
    simp only [Floor,cons,List.length_append,List.length_cons] at ih ⊢
    by_cases reserve : FSE.frequency x = -1
    · rw [reserve] at ih fee
      have less : count tail+1 ≤ m := by
        simp only [show (-1 : Int).natAbs = 1 by rfl] at ih
        omega
      have limit := rareMono less
      rw [ite_eq_left reserve,debt]
      simp only [show (-1 : Int).natAbs = 1 by rfl] at ih
      omega
    · rw [ite_eq_right reserve,Nat.add_zero]
      omega
  | skip _ _ _ _ ih =>
    simp only [Floor,skipped,List.length_append,List.length_replicate] at ih ⊢
    omega

end RCompress.Zstd.Huffman.Reduction
