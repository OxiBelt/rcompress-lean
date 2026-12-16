import RCompress.Formats.Zstd.Huffman.Reduction.PositiveMass

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def arrange (n r k : Nat) : Distribution :=
  List.replicate k (-1 : Int) ++ (if n = r then [] else [(↑(n-r) : Int)]) ++
    List.replicate (r-k) (-1)

theorem first (n r : Nat) (less : r < n) :
    arrange n r 0 = (↑(n-r) : Int) :: List.replicate r (-1) := by
  simp [arrange,show n ≠ r by omega]

theorem only (n : Nat) : arrange n n 0 = List.replicate n (-1) := by simp [arrange]

theorem step (n r k : Nat) :
    arrange (n+1) (r+1) (k+1) = -1 :: arrange n r k := by
  simp only [arrange,List.replicate_succ,Nat.add_sub_add_right,Nat.add_right_cancel_iff,
    List.cons_append]

theorem size {n r k : Nat} (le : k ≤ r) :
    (arrange n r k).length = r + (if n = r then 0 else 1) := by
  unfold arrange
  split <;> simp only [List.length_append,List.length_replicate,List.length_nil,
    List.length_cons] <;> omega

theorem valid {n r k : Nat} (low : k ≤ r) (cap : r ≤ n) :
    Fits n (arrange n r k) ∧ count (arrange n r k) = r := by
  induction k generalizing r n with
  | zero =>
    by_cases all : n = r
    · subst r
      rw [only]
      exact ⟨(allReserved n).1,(allReserved n).2.1⟩
    rw [first _ _ (by omega),Fits,cons,Int.natAbs_natCast,Nat.sub_sub_self cap,
      (allReserved r).2.1,ite_eq_right (by omega)]
    exact ⟨⟨by omega,by omega,by omega,(allReserved r).1⟩,rfl⟩
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨h,e⟩ := ih (r := r) (n := n) (by omega) (by omega)
        simp [step,Fits,h,cons,e]

end RCompress.Zstd.Huffman.Reduction
