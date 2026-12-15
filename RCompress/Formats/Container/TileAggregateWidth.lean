import RCompress.Formats.Container.TileAggregate

namespace RCompress.Container.Tiles.Aggregate

theorem relative (a k : Nat) (le : k ≤ a) :
    (a-k)*(a+1)^k ≤ a*a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm]
    have aux : (a-(k+1))*(a+1) ≤ (a-k)*a := by
      rw [Nat.mul_add,Nat.mul_one,show a-k = (a-(k+1))+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    calc
      _ ≤ (a-k)*a*(a+1)^k := Nat.mul_le_mul_right _ aux
      _ = (a-k)*(a+1)^k*a := by ac_rfl
      _ ≤ a*a^k*a := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by ac_rfl

theorem double (a q : Nat) (large : 2*q ≤ a) (pos : 0 < a) :
    (a+1)^q ≤ 2*a^q := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ 2*(a-q)*(a+1)^q := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((a-q)*(a+1)^q) := by rw [Nat.mul_assoc]
    _ ≤ 2*(a*a^q) := Nat.mul_le_mul_left _ (relative a q (by omega))
    _ = _ := by ac_rfl

open Density

theorem from_small {l h q j k n b : Nat} (rates : Bounds q l h)
    (factor : Join q n j k) (large : 2*q ≤ 2^b) (near : count n ≤ 2^b+1) :
    l*n ≤ k+1+b*q := by
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left rates.lower n)
  apply Nat.le_trans (copies q n).1
  rw [Nat.mul_comm q n]
  apply Nat.le_trans factor.upper
  rw [Nat.pow_one,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left near q)
    (double _ q large (Nat.two_pow_pos _)))

end RCompress.Container.Tiles.Aggregate

namespace RCompress.Container.Tiles.Aggregate

open Density

theorem not_next {n : Nat} (big : 463 ≤ n) (cap : n < 2^63) :
    2^(width n-1)+1 < count n := by
  obtain ⟨low,high⟩ := plane big
  have le : 157 ≤ width n - 1 := by
    unfold lowerRate stride biasHi at low
    omega
  have large : 2*stride ≤ 2^(width n-1) := Nat.pow_le_pow_right (show 0 < 2 by decide) le
  apply Nat.lt_of_not_ge
  intro close
  have bound := from_small slopes (correction big) large close
  have closed := formula cap
  rw [fast,ite_eq_right (by omega)] at closed
  unfold stride lowerRate biasHi at bound
  omega

def need (n : Nat) :=
  if n ≤ 1 ∨ n = 3 then fast (n+4)-2 else fast (n+4)-1

def valid (n : Nat) :=
  decide (offset (n+1) ≤ 2^(need n) ∧ (need n = 0 ∨ 2^(need n-1) < offset (n+1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem initial_checks : (List.range 459).all valid = true := by decide +kernel

theorem exact {n : Nat} (cap : n+4 < 2^63) (w : Nat) :
    offset (n+1) ≤ 2^w ↔ need n ≤ w := by
  by_cases lt : n < 459
  · have h := List.all_eq_true.mp initial_checks n (List.mem_range.mpr lt)
    rw [valid,decide_eq_true_eq] at h
    constructor
    · intro le
      rcases h.2 with z|strict
      · omega
      by_cases enough : need n ≤ w
      · exact enough
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show w ≤ need n-1 by omega)
      omega
    · exact fun le => Nat.le_trans h.1 (Nat.pow_le_pow_right (by decide) le)
  · rw [need,ite_eq_right (by omega),← formula cap]
    have big : 463 ≤ n+4 := by omega
    have eq : 2*offset (n+1)+1 = count (n+4) := cost (n+1)
    constructor
    · intro le
      by_cases smaller : width (n+4)-1 ≤ w
      · exact smaller
      have step := Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show w+1 ≤ width (n+4)-1 by omega)
      rw [Nat.pow_succ] at step
      have := not_next big cap
      omega
    · intro le
      have high := (capacity (n+4) (w+1)).mpr (by omega)
      rw [Nat.pow_succ] at high
      omega

end RCompress.Container.Tiles.Aggregate

namespace RCompress.Container.Tiles.Aggregate

theorem sufficient_bits (p : Policy) (s : Brotli.Standard) {n : Nat} (ok : Room n) (w : Nat) :
    Sufficient p s n (2^w) ↔ need n ≤ w := by
  rw [minimum p s ok,exact (by have := ok.cap;omega)]

theorem exceptional (n : Nat) :
    need n ≠ Density.fast (n+4)-1 ↔ n = 0 ∨ n = 1 ∨ n = 3 := by
  have ge : 2 ≤ Density.fast (n+4) := by
    rw [Density.fast,ite_eq_right (by omega)]
    omega
  rw [need]
  split <;> omega

end RCompress.Container.Tiles.Aggregate
