import RCompress.Formats.Brotli.Segmentation.BothWidths

namespace RCompress.Brotli.Segment

namespace Joint

/-- At stride s and radix d, select positions whose current
    mixed-radix digit is zero. -/
def stripe (s d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (2^s-1) ||| (stripe s d k <<< (s*d))

theorem stripeBit {s d k q : Nat} (step : 0 < s) (radix : 0 < d)
    (room : q < s*d*k) : (stripe s d k).testBit q ↔ q/s%d = 0 := by
  induction k generalizing q with
  | zero => simp at room
  | succ k ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    by_cases low : q < s*d
    · have digit : q/s < d := (Nat.div_lt_iff_lt_mul step).mpr (by
        rw [Nat.mul_comm];exact low)
      rw [Nat.mod_eq_of_lt digit,Nat.div_eq_zero_iff]
      omega
    · have le : s ≤ s*d := by
        have h := Nat.mul_le_mul_left s radix
        rwa [Nat.mul_one] at h
      rw [Nat.mul_succ] at room
      rw [or_iff_right (by omega),and_iff_right (by omega),ih (by omega)]
      have h := Nat.add_mul_div_left (q-s*d) d step
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h,Nat.add_mod_right]

def cap := 6912

def Aligned (s d : Nat) := 0 < s ∧ 0 < d ∧ s*d ∣ cap

def mask (s d : Nat) := stripe s d (cap/(s*d))

theorem maskBit {s d i : Nat} (valid : Aligned s d) (hit : i < cap) :
    (mask s d).testBit i ↔ i/s%d = 0 := by
  exact stripeBit valid.1 valid.2.1 (by rw [Nat.mul_div_cancel' valid.2.2];exact hit)

theorem aligned :
    Aligned 1 3 ∧ Aligned 3 3 ∧ Aligned 9 3 ∧
    Aligned 27 4 ∧ Aligned 108 4 ∧ Aligned 432 4 ∧ Aligned 1728 4 := by
  unfold Aligned
  decide

end Joint

end RCompress.Brotli.Segment
