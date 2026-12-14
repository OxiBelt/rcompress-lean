import RCompress.Prefix.CountDigits
import RCompress.Prefix.ProfileRank

namespace RCompress.PrefixCode.Threshold.Series
open Enumerate

/-- A prefix of the next layer. The truncation retains budget
    indices 0 through 254. -/
def upto (prev : Nat → Nat) : Nat → Nat
  | 0 => prev 0
  | k+1 => (upto prev k + prev (k+1) * radix^(k+1)) % top

def layer : Nat → Nat → Nat
  | 0,_ => (top-1)/(radix-1)
  | n+1,p => upto (layer n) (min 254 (2*p))

def result (n : Nat) := layer n 1 / radix^254

variable {r p b k : Nat}

theorem sum_cap {f : Nat → Nat} {m : Nat} (hi : ∀ i, i < k → f i ≤ m) :
    prefixSum f k ≤ k*m := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [prefixSum,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i le => hi i (by omega))) (hi k (by omega))

theorem bound (le : b ≤ 254) (p r : Nat) : count r p b ≤ 255^r := by
  induction r generalizing b p with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [count,Nat.pow_succ']
    refine Nat.le_trans (sum_cap (m := 255^r) ?_) (Nat.mul_le_mul_right _ (by omega))
    intro i _
    exact ih (by omega) i

theorem small (cap : r ≤ 10) (p : Nat) {i : Nat} (le : i < 255) :
    count r p i < radix :=
  Nat.lt_of_le_of_lt (Nat.le_trans (bound (by omega) p r) (Nat.pow_le_pow_right
    (by decide : 0 < 255) cap)) (by decide +kernel)

def partialSum (r k b : Nat) :=
  prefixSum (fun a => count r a (b-a)) (min b k+1)

theorem advance (r k b : Nat) :
    partialSum r (k+1) b = partialSum r k b + shift (k+1) (count r (k+1)) b := by
  unfold partialSum shift
  split
  next yes =>
    rw [Nat.min_eq_right yes,Nat.min_eq_right (by omega : k ≤ b),prefixSum]
  next no =>
    rw [Nat.min_eq_left (by omega : b ≤ k+1),Nat.min_eq_left (by omega : b ≤ k),Nat.add_zero]
    rfl

theorem sum_small (cap : r+1 ≤ 10) (k : Nat) {i : Nat} (le : i < 255) :
    partialSum r k i < radix := by
  have enough := small cap k le
  rw [count] at enough
  exact Nat.lt_of_le_of_lt (monotone (by omega)) enough

theorem prefix_correct (cap : r+1 ≤ 10)
    (prev : ∀ p, layer r p = digits (count r p) 255) (k : Nat) :
    upto (layer r) k = digits (partialSum r k) 255 := by
  induction k with
  | zero =>
    rw [upto,prev]
    apply congr
    intro i _
    simp [partialSum,prefixSum]
  | succ k ih =>
    rw [upto,ih,prev]
    have sum : partialSum r (k+1) =
        fun b => partialSum r k b + shift (k+1) (count r (k+1)) b := funext (advance r k)
    have fit : digits (partialSum r (k+1)) 255 < top :=
      bounded (fun i lt => sum_small cap _ lt)
    conv => rhs; rw [← Nat.mod_eq_of_lt fit]
    rw [sum,plus,top,Nat.add_mod,shifted,← Nat.add_mod]

theorem correct (cap : r ≤ 10) (p : Nat) : layer r p = digits (count r p) 255 := by
  induction r generalizing p with
  | zero => exact initial
  | succ r ih =>
    rw [layer,prefix_correct cap (ih (by omega))]
    apply congr
    intro b lt
    rw [partialSum,count,show min b (min 254 (2*p)) = min b (2*p) by omega]

theorem result_eq (cap : r ≤ 10) : result r = count r 1 254 := by
  rw [result,correct cap]
  exact highest (fun _ lt => small cap _ (by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cardinal : count 10 1 254 = 43439245624 := by
  rw [← result_eq (by decide : 10 ≤ 10)]
  decide +kernel

end RCompress.PrefixCode.Threshold.Series
