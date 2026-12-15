import RCompress.Spec.PriceCurves

namespace RCompress.Deflate.Describe.Number.Cache

variable {r s d i n x y z : Nat} {c : Counts}

theorem base_limit (a : r ≤ 7) (b : s ≤ 7) (e : d ≤ 7) (h : permits r s d n i c) :
    shortPrice (Joint.repeated r s i d) 0 c + 77*c.t ≤ 7*n := by
  have l := h.1
  unfold Counts.least at l
  have x := Nat.mul_le_mul_left c.d e
  have y := Nat.mul_le_mul_left c.r (show r+2 ≤ 9 by omega)
  have t := Nat.mul_le_mul_left c.s (show s+3 ≤ 10 by omega)
  change c.d*d+c.r*(r+2)+c.s*(s+3)+_ ≤ _
  omega

theorem rise (lo : 1 ≤ i)
    (first : Least r s d n i x) (next : Least r s d n (i+1) y) :
    x ≤ y := by
  obtain ⟨c,valid,eq⟩ := next.1
  have le := first.2 _ (change valid (Or.inl lo))
  rw [linear _ _ _ _ _ _ (Nat.le_succ i)] at eq
  omega

theorem slope (a : r ≤ 7) (b : s ≤ 7) (e : d ≤ 7)
    (first : Least r s d n 1 x) (next : Least r s d n 2 y) :
    12*(y-x) ≤ n+1 ∧ 8*(y-x) ≤ x ∧ x+69*(y-x) ≤ 7*n := by
  obtain ⟨c,valid,equal⟩ := first.1
  have up := next.2 _ (change valid (Or.inl (by decide)))
  rw [linear _ _ _ _ _ _ (by decide : 1 ≤ 2),equal] at up
  have size := base_limit a b e valid
  change shortPrice (Joint.repeated r s 1 d) 0 c + c.t*8 = x at equal
  by_cases small : n < 11
  · have := none_used valid (.inl small);omega
  · have upper := long_upper (Nat.le_of_not_gt small) (by decide) first
    unfold height at upper
    omega

theorem concavity (lo : 1 ≤ i)
    (a : Least r s d n i x) (b : Least r s d n (i+1) y) (e : Least r s d n (i+2) z) :
    x+z ≤ 2*y := by
  obtain ⟨c,valid,equal⟩ := b.1
  have lower := a.2 _ (change valid (Or.inl lo))
  have upper := e.2 _ (change valid (Or.inl (by omega)))
  rw [linear _ _ _ _ _ _ (Nat.le_succ (i+1)),equal] at upper
  rw [linear _ _ _ _ _ _ (Nat.le_succ i)] at equal
  rw [show (i+1).succ - (i+1) = 1 by omega,Nat.mul_one] at upper
  rw [show i.succ - i = 1 by omega,Nat.mul_one] at equal
  omega

end RCompress.Deflate.Describe.Number.Cache
