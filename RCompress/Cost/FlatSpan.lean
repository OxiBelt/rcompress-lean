import RCompress.Cost.FlatFee

namespace RCompress.Brotli.Run.FlatCost
open Wire PrefixCode

def optimum (d : Nat) :=
  if d ≤ 3 then 10+2^d else if d = 4 then 25 else if d ≤ 6 ∨ d = 8 then 28 else 32

variable {es : List Nat} {s d k l : Nat} {ops : List Op} {a : Alphabet}

theorem upper (d : Nat) : optimum d ≤ 32 := by
  unfold optimum;split
  next h =>
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  split <;> first | omega | split <;> omega

theorem direct_fee (d : Nat) : optimum d ≤ 10+2^d := by
  by_cases low : d ≤ 3
  · rw [optimum,ite_eq_left low]
    exact Nat.le_refl _
  by_cases four : d = 4
  · subst d;decide
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ d by omega)
  have := upper d;omega

theorem arithmetic (d l k : Nat) (used : 0 < k) (needed : d ≠ 8 → 1 ≤ l)
    (span : 2^d ≤ l + capacity 4 k) :
    optimum d ≤ 2 + 2*(if 7 ≤ d ∧ d ≠ 8 then 7 else 6) + l + 3*k + (if d = 8 then 2 else 4) := by
  have global := upper d
  by_cases big : 4 ≤ k
  · by_cases high : 7 ≤ d
    · by_cases eight : d = 8
      · subst d;simp;rw [show optimum 8 = 28 by decide];omega
      · have := needed eight;rw [ite_eq_left ⟨high,eight⟩,ite_eq_right eight];omega
    have cost : optimum d ≤ 28 := by
      unfold optimum
      split
      next first =>
        have := Nat.pow_le_pow_right (by decide : 0 < 2) first;omega
      split <;> first | omega | split <;> omega
    simp only [high,false_and,↓reduceIte,show d ≠ 8 by omega];omega
  by_cases high : 7 ≤ d
  · have small := monotone (by decide : 2 ≤ 4) (show k ≤ 3 by omega)
    rw [show capacity 4 3 = 86 by decide] at small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) high
    omega
  simp only [high,false_and,↓reduceIte,show d ≠ 8 by omega]
  have pos := needed (by omega)
  have table : (d ≤ 3 ∧ optimum d ≤ 18) ∨
      (d = 4 ∧ optimum d = 25 ∧ 2^d = 16) ∨
      (5 ≤ d ∧ optimum d = 28 ∧ 32 ≤ 2^d) := by
    by_cases lo : d ≤ 3
    · exact .inl ⟨lo,by rw [optimum,ite_eq_left lo];have := Nat.pow_le_pow_right (by decide : 0 < 2) lo;omega⟩
    by_cases mid : d = 4
    · subst d;decide
    exact .inr (.inr ⟨by omega,by simp [optimum,lo,mid,show d ≤ 6 by omega],
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ d by omega)⟩)
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · rw [first] at span;omega
  · rw [show capacity 4 2 = 22 by decide] at span;omega
  · omega

theorem earliest (bound : d ≤ 15) :
    7 ≤ d → 9 ≤ clOrder.idxOf d := by
  intro low
  have table : ∀ i : Fin 16, 7 ≤ i.val → 9 ≤ clOrder.idxOf i.val := by decide +kernel
  exact table ⟨d,Nat.lt_succ_of_le bound⟩ low

theorem through (active : 0 < width (placeLengths (List.replicate s 0 ++ es)) d)
    (small : d < 18) : clOrder.idxOf d < s+es.length := by
  rw [width,placeLengths,List.getElem?_map,List.getElem?_range small] at active
  have inside := width_pos (show 0 < width (List.replicate s 0 ++ es) (clOrder.idxOf d) from active)
  rwa [List.length_append,List.length_replicate] at inside

end RCompress.Brotli.Run.FlatCost
