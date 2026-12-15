import RCompress.Cost.CombOptimum

namespace RCompress.PrefixCode.Bid.Comb

theorem quadratic {n : Nat} (big : 4 ≤ n) : n*n ≤ 2^n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases base : n = 3
    · subst n;decide
    · have lo : 4 ≤ n := by omega
      have le := Nat.mul_le_mul_right n lo
      have old := ih lo
      rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ];omega

theorem limit (q : Nat) :
    let b := 2*q+6
    q*b < peak (exampleWeights b) := by
  let b := 2*q+6
  have hi : 4 ≤ b := by unfold b;omega
  have bound := quadratic hi
  have cap := (units (show 3 ≤ b by omega)).2.1
  have eq : b*b = 2*(q*b)+6*b := by
    change (2*q+6)*b = _
    rw [Nat.add_mul,Nat.mul_assoc]
  change q*b < peak (exampleWeights b)
  rw [largest (by omega),head]
  omega

/-- No fixed coefficient below one on the largest frequency
    works at every depth, even with all weights positive. -/
theorem sharp (q : Nat) (pos : 0 < q) :
    ∃ b xs ys, Source b xs ∧ PM.Complete xs.length b ys ∧
      (∀ other, PM.Kraft xs.length b other → PM.pathCost xs ys ≤ PM.pathCost xs other) ∧
      (q-1)*peak xs < q*(PM.pathCost xs (build b xs)-PM.pathCost xs ys) := by
  let b := 2*q+6
  have high : 3 ≤ b := by unfold b;omega
  refine ⟨b,exampleWeights b,cheap b,ready high,feasible high,fun _ => optimum high,?_⟩
  have gap := error_eq high
  have le : q*b < peak (exampleWeights b) := limit q
  have scaled := congrArg (q * ·) gap
  simp only [Nat.mul_add] at scaled
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub]
  have full := Nat.mul_le_mul_right (peak (exampleWeights b)) pos
  omega

end RCompress.PrefixCode.Bid.Comb
