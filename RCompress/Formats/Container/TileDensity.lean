import RCompress.Formats.Container.TileUnpack

namespace RCompress.Container.Tiles.Density

theorem product (m n : Nat) :
    count m * count n ≤ count (m+n) ∧ count (m+n) ≤ count (m+3)*count n := by
  induction n using words.induct with
  | case1 | case2 | case3 | case4 =>
    simp only [show count 0 = 1 from rfl,show count 1 = 1 from rfl,
      show count 2 = 1 from rfl,show count 3 = 1 from rfl,Nat.mul_one]
    constructor <;> apply Register.monotone <;> omega
  | case5 n ih hi =>
    rw [show m+(n+4) = (m+n)+4 by omega,recurrence,recurrence,
      Nat.mul_add,Nat.mul_add,← Nat.mul_assoc _ 2,← Nat.mul_assoc _ 2,
      Nat.mul_comm (count m) 2,Nat.mul_comm (count (m+3)) 2,
      Nat.mul_assoc 2,Nat.mul_assoc 2]
    rw [← Nat.add_assoc m n 3] at ih
    omega

theorem copies (m k : Nat) :
    (count m)^k ≤ count (m*k) ∧ count (m*k) ≤ (count (m+3))^k := by
  induction k with
  | zero => exact ⟨by simp;exact Nat.le_refl _,by simp;exact Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_succ,Nat.add_comm (m*k) m,
      Nat.mul_comm _ (count m),Nat.mul_comm _ (count (m+3))]
    have h := product m (m*k)
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ ih.1) h.1,
      Nat.le_trans h.2 (Nat.mul_le_mul_left _ ih.2)⟩

structure Bounds (q lo hi : Nat) : Prop where
  step : 0 < q
  lower : 2^lo ≤ count q
  upper : count (q+3) ≤ 2^hi

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

variable {q lo hi w n : Nat}

theorem necessary (b : Bounds q lo hi) (cap : count n ≤ 2^w) :
    lo*(n-3) ≤ w*q := by
  by_cases small : n ≤ 3
  · rw [Nat.sub_eq_zero_of_le small,Nat.mul_zero];exact Nat.zero_le _
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [Nat.pow_mul,Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left b.lower (n-3))
  apply Nat.le_trans (copies q (n-3)).1
  rw [Nat.mul_comm]
  apply Nat.le_trans (copies (n-3) q).2
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.pow_le_pow_left cap q

theorem enough (b : Bounds q lo hi) (ok : hi*n ≤ w*q) : count n ≤ 2^w := by
  apply (Nat.pow_le_pow_iff_left (n := q) (Nat.ne_of_gt b.step)).mp
  apply Nat.le_trans (copies n q).1
  rw [Nat.mul_comm]
  apply Nat.le_trans (copies q n).2
  apply Nat.le_trans (Nat.pow_le_pow_left b.upper n)
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) ok

theorem checkpoint (p : Policy) (s : Brotli.Standard) (fits : Room n) (b : Bounds q lo hi) :
    (Sufficient p s n (2^w) → lo*(n-3) ≤ w*q) ∧
      (hi*n ≤ w*q → Sufficient p s n (2^w)) :=
  ⟨fun h => necessary b ((minimum p s fits).mp h),
    fun h => (minimum p s fits).mpr (enough b h)⟩

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

set_option maxRecDepth 8192 in
theorem coarse : Bounds 1024 640 643 := by
  constructor <;> decide +kernel

def width (n : Nat) : Nat := if count n == 1 then 0 else (count n - 1).log2 + 1

theorem capacity (n w : Nat) : count n ≤ 2^w ↔ width n ≤ w := by
  have pos := positive n
  unfold width
  by_cases single : count n = 1
  · rw [single,ite_eq_left (by rfl)]
    exact iff_of_true (Nat.two_pow_pos w) (Nat.zero_le _)
  · have ne : count n - 1 ≠ 0 := by omega
    rw [ite_eq_right (by simpa using single)]
    have h := Nat.log2_lt (k := w) ne
    omega

theorem envelope {q lo hi : Nat} (b : Bounds q lo hi) (n : Nat) :
    lo*(n-3) ≤ width n*q ∧ width n*q < hi*n+q := by
  constructor
  · exact necessary b ((capacity ..).mpr (Nat.le_refl _))
  · by_cases z : width n = 0
    · rw [z,Nat.zero_mul];have := b.step;omega
    apply Nat.lt_of_not_ge
    intro h
    have le : hi*n ≤ (width n-1)*q := by rw [Nat.sub_mul,Nat.one_mul];omega
    have := (capacity ..).mp (enough b le)
    omega

end RCompress.Container.Tiles.Density
