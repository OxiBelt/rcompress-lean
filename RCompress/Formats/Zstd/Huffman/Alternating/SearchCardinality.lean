import RCompress.Formats.Zstd.Huffman.Alternating.HistogramSize

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

theorem countCap (m k : Nat) : (tables m k).length ≤ (m+2)^k := by
  induction k generalizing m with
  | zero =>
    rw [tables,Nat.pow_zero]
    split <;> simp
  | succ k ih =>
    rw [tables]
    split
    next z =>
      subst m
      exact Nat.two_pow_pos _
    next nz =>
      have limit (choices : List Int) :
          (choices.flatMap (fun x => (tables (m-x.natAbs) k).map (x::·))).length ≤
          (m+2)^k * choices.length := by
        induction choices with
        | nil => simp
        | cons x xs next =>
          rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
          have := Nat.le_trans (ih (m-x.natAbs)) (Nat.pow_le_pow_left
            (show m-x.natAbs+2 ≤ m+2 by omega) k)
          omega
      have cap : (values m).length = m+2 := by simp [values,nz,Nat.add_assoc]
      have h := limit (values m)
      rw [cap] at h
      rw [Nat.pow_succ]
      exact h

theorem high {m k : Nat} (mass : m ≤ 64) (symbols : k ≤ 12) :
    (tables m k).length ≤ 66^12 :=
  Nat.le_trans (countCap m k) (Nat.le_trans (Nat.pow_le_pow_left (by omega : m+2 ≤ 66) k)
    (Nat.pow_le_pow_right (by decide) symbols))

theorem vectorBound {m cap k : Nat} (hi : m ≤ cap) :
    (sizes cap k)[m]?.getD 0 ≤ (m+2)^k := by
  rw [census hi];exact countCap ..

end RCompress.Zstd.Huffman.Alternating
