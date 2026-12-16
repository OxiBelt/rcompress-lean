import RCompress.Formats.Deflate.Learned.DistanceCharge

namespace RCompress.Deflate.Learned
open PrefixCode.Dual

theorem expense {x n : Nat} (low : x ≤ n) (small : n ≤ 5) :
    slots 15 n + (if x = n then 0 else 1024) ≤ slots 15 x := by
  unfold slots
  by_cases eq : x = n
  · rw [eq,ite_eq_left rfl,Nat.add_zero];exact Nat.le_refl _
  have hi : x < n := by omega
  have base : 2^10 ≤ (2:Nat)^(15-n) := Nat.pow_le_pow_right (by decide) (by omega)
  have double : (2:Nat)^(15-n+1) ≤ 2^(15-x) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at double
  rw [ite_eq_right eq]
  omega

theorem pigeonhole {i j k l m : Nat} (unique : [i,j,k,l,m].Nodup) :
    0 < extra i ∨ 0 < extra j ∨ 0 < extra k ∨ 0 < extra l ∨ 0 < extra m := by
  by_cases hit : [i,j,k,l,m] ⊆ List.range 4
  · have le := unique.length_le_of_subset hit
    rw [List.length_range] at le
    exact (by decide : ¬5 ≤ 4) le |>.elim
  · unfold extra
    simp [List.subset_def] at hit
    grind

theorem five {a b c d e : Nat} (one : a ≤ 1) (two : b ≤ 2)
    (three : c ≤ 3) (four : d ≤ 4) (five : e ≤ 5)
    (short : a ≠ 1 ∨ b ≠ 2 ∨ c ≠ 3 ∨ d ≠ 4 ∨ e ≠ 5) :
    2^15 ≤ slots 15 a + slots 15 b + slots 15 c + slots 15 d + slots 15 e := by
  have h1 := expense one (by decide)
  have h2 := expense two (by decide)
  have h3 := expense three (by decide)
  have h4 := expense four (by decide)
  have h5 := expense five (by decide)
  unfold slots at *
  rcases short with ne|ne|ne|ne|ne
  · rw [ite_eq_right ne] at h1;omega
  · rw [ite_eq_right ne] at h2;omega
  · rw [ite_eq_right ne] at h3;omega
  · rw [ite_eq_right ne] at h4;omega
  · rw [ite_eq_right ne] at h5;omega

end RCompress.Deflate.Learned
