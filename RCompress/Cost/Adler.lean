import RCompress.Algorithms.AdlerBatch

namespace RCompress.Adler

def reductions (adaptive : Bool) (s : Pair) (xs : Bytes) : Nat :=
  if xs = [] then 0
  else
    let n := if adaptive then batchSize s else 5552
    1 + reductions adaptive (reduce (raw s (xs.take n))) (xs.drop n)
termination_by xs.length
decreasing_by
  have := range s
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop]
  split <;> omega

theorem reduction_bounds (adaptive : Bool) (s : Pair) (xs : Bytes) :
    let count := reductions adaptive s xs
    xs.length ≤ count*(if adaptive then 5803 else 5552) ∧
    count*5552 ≤ xs.length + 5551 := by
  rw [reductions]
  split
  next empty => subst xs; simp
  next ne =>
    let n := if adaptive then batchSize s else 5552
    have pos := List.length_pos_iff.mpr ne
    have bound := range s
    have count := reduction_bounds adaptive (reduce (raw s (xs.take n))) (xs.drop n)
    simp only [List.length_drop] at count
    unfold n at count
    cases adaptive <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
termination_by xs.length
decreasing_by
  have := range s
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop]
  split <;> omega

theorem fixed_count (s : Pair) (xs : Bytes) :
    reductions false s xs = (xs.length + 5551)/5552 := by
  have upper := reduction_bounds false s xs
  simp only [Bool.false_eq_true,↓reduceIte] at upper
  omega

theorem adaptive_le (s : Pair) (xs : Bytes) : reductions true s xs ≤ reductions false s xs := by
  have bound := reduction_bounds true s xs
  rw [fixed_count]
  omega

/-- If a pair of modulo reductions costs C and each binary decision
    costs D, there is no win when C ≤ 8D. This deliberately favors the
    adaptive variant by omitting bound arithmetic and other setup. -/
theorem fixed_dominates (s : Pair) (xs : Bytes) {cost decision : Nat}
    (price : cost ≤ 8*decision) :
    reductions false s xs * cost ≤ reductions true s xs * (cost + 8*decision) := by
  have lower := reduction_bounds true s xs
  simp only [↓reduceIte] at lower
  have le : reductions false s xs ≤ 2*reductions true s xs := by
    rw [fixed_count]
    omega
  have cap := Nat.mul_le_mul_left (reductions true s xs) price
  have twice := Nat.mul_le_mul_right cost le
  rw [Nat.mul_assoc] at twice
  rw [Nat.mul_add]
  omega

/-- Worst possible reduction-count savings for long inputs. -/
theorem long_limit (s : Pair) (xs : Bytes) :
    5552 * (reductions false s xs - reductions true s xs) ≤
      251 * reductions true s xs + 5551 := by
  have lower := reduction_bounds true s xs
  simp only [↓reduceIte] at lower
  rw [fixed_count]
  omega

end RCompress.Adler
