import RCompress.Prefix.Numerals

namespace RCompress.PrefixCode.Numerals
open Wire

def deep (ls : List Nat) (k : Nat) := ls.countP (fun x => k ≤ x)

theorem partition (ls : List Nat) (k : Nat) :
    deep ls k = ls.count k + deep ls (k+1) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [deep,List.countP_cons,List.count_cons,beq_iff_eq,decide_eq_true_eq] at *
    by_cases less : x < k
    · rw [ite_eq_right (by omega : ¬ k ≤ x),ite_eq_right (by omega : x ≠ k),
        ite_eq_right (by omega : ¬ k+1 ≤ x)];omega
    by_cases equal : x = k
    · subst x;simp [show ¬k+1≤k by omega];omega
    rw [ite_eq_left (by omega : k ≤ x),ite_eq_right equal,ite_eq_left (by omega : k+1 ≤ x)]
    omega

variable {ls : List Nat} {d k i : Nat}

/-- At a complete level the initial value is zero. One level up each
    unused prefix must have at least two descendants. -/
theorem population {k : Nat} (fits : Fits ls d) (filled : used ls d = 2^d) (le : k ≤ d) :
    2*base .longerFirst ls k ≤ deep ls (k+1) := by
  by_cases exact : k = d
  · subst k;simp [base,filled]
  have next := population fits filled (show k+1 ≤ d by omega)
  have parent := fits.level le
  have child := fits.level (show k+1 ≤ d by omega)
  rw [partition]
  simp only [base] at next ⊢
  rw [used,Nat.pow_succ] at next child
  omega
termination_by d-k

theorem rank_bound (fits : Fits ls d) (filled : used ls d = 2^d) (active : Present ls i k) :
    numeral .longerFirst ls i k < deep ls k := by
  have slots := population fits filled (active.depth_le fits)
  have := active.rank_lt
  rw [numeral,partition];omega

theorem byte (fits : Fits ls d) (filled : used ls d = 2^d) (cap : ls.length ≤ 256)
    (i : Nat) : (lookup (compile ls d) i).data < 256 := by
  obtain ⟨ok,w,code⟩ := full fits i
  by_cases live : 0 < width ls i
  · have active := width_spec live
    have lt := numeral_fits .longerFirst fits active
    have eq : (lookup (compile ls d) i).data = numeral .longerFirst ls i (width ls i) := by
      have bits := congrArg value code
      rw [word,high,List.reverse_reverse,value_low lt,Reservoir.bits,value_low ok] at bits
      exact bits
    rw [eq]
    exact Nat.lt_of_lt_of_le (rank_bound fits filled active)
      (Nat.le_trans List.countP_le_length cap)
  · rw [Reservoir.Valid,w,show width ls i = 0 by omega] at ok
    omega

theorem sharp :
    let ls := List.replicate 256 8
    Fits ls 8 ∧ used ls 8 = 2^8 ∧ numeral .longerFirst ls 255 8 = 255 := by
  decide +kernel

/-- The completeness premise is essential even when depth fits. -/
theorem incomplete :
    Fits [11] 11 ∧ numeral .longerFirst [11] 0 11 = 2047 := by decide +kernel

end RCompress.PrefixCode.Numerals
