import RCompress.Cost.GrowthBill

namespace RCompress.PrefixCode.Threshold.Slice

/-- Transpose the cell-by-stage summation. At each chain step, only
    a suffix of the allocated budget interval makes a further query. -/
def suffixes (p start n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    suffixes p start n t + (start+n - max start (p+capacity p t+1))

theorem empty_sum (p start r : Nat) : suffixes p start 0 r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [suffixes,ih]; omega

theorem marginal {p : Nat} (pos : 0 < p) (start n : Nat) {q r : Nat} (le : q ≤ r) :
    suffixes p start (n+1) q =
      suffixes p start n q + min q (steps p (start+n-p) r) := by
  induction q with
  | zero => simp [suffixes]
  | succ q ih =>
    rw [suffixes,suffixes,ih (by omega)]
    have test := step_limit p (start+n-p) r q
    omega

theorem transposed {p : Nat} (pos : 0 < p) (start n r : Nat) :
    suffixes p start n r =
      ((List.range n).map fun i => steps p (start+i-p) r).sum := by
  induction n with
  | zero => exact empty_sum ..
  | succ n ih =>
    rw [marginal pos start n (Nat.le_refl r),Nat.min_eq_right (steps_bound ..),
      List.range_succ,List.map_append,List.sum_append,ih]
    simp

def fastRow (B j : Nat) :=
  ((List.range (ceiling j-1)).map fun i =>
    suffixes (i+1) (lo B j (i+2)) (span B j (i+2)) (9-j)).sum

def fastTotal (B : Nat) := ((List.range 8).map (fastRow B)).sum

theorem fast_eq (B : Nat) : totalCalls B = fastTotal B := by
  rw [totalCalls,fastTotal]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [rowCalls,fastRow]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [calls,transposed (Nat.zero_lt_succ i)]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem actual : totalCalls 254 = 46847 ∧ totalCalls 127 = 17966 := by
  rw [fast_eq,fast_eq]
  decide +kernel

end RCompress.PrefixCode.Threshold.Slice
