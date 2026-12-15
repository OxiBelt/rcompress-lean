import RCompress.Formats.Container.TilePowers

namespace RCompress.Container.Tiles.Density

structure Join (q n j k : Nat) : Prop where
  lower : 2^j*(count n)^q ≤ 4*count (n*q)
  upper : count (n*q) ≤ 2^k*(count n)^q

theorem join {l h d i n q j k : Nat} (grid : Ratio.Square l h d i) (pos : 0 < d)
    (low : l ≤ 4*d) (high : d ≤ h) (large : i ≤ n) (step : 0 < q)
    (correction : 2^j*d^q ≤ l^q ∧ h^q ≤ 2^k*d^q) : Join q n j k := by
  have power := Ratio.powers grid low high large step
  have strict := Nat.pow_pos pos (n := q)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ strict
    calc
      _ = 2^j*d^q*(count n)^q := by ac_rfl
      _ ≤ l^q*(count n)^q := Nat.mul_le_mul_right _ correction.1
      _ ≤ 4*d^q*count (n*q) := power.1
      _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ strict
    calc
      _ ≤ h^q*(count n)^q := power.2
      _ ≤ 2^k*d^q*(count n)^q := Nat.mul_le_mul_right _ correction.2
      _ = _ := by ac_rfl

structure Plane (q l h j k n w : Nat) : Prop where
  lower : l*n ≤ k+w*q
  upper : j+w*q < 2+h*n+q

theorem linear {q l h j k n : Nat} (b : Bounds q l h) (extra : Join q n j k) (pos : 0 < width n) :
    Plane q l h j k n (width n) := by
  constructor
  · apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
    have upper := (capacity n (width n)).mpr (Nat.le_refl _)
    apply Nat.le_trans (Nat.pow_le_pow_left b.lower n)
    apply Nat.le_trans (copies q n).1
    rw [Nat.mul_comm q n]
    exact Nat.le_trans extra.upper (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper q))
  · have strict : 2^(width n-1) < count n := by
      apply Nat.lt_of_not_ge
      intro bad
      have := (capacity ..).mp bad
      omega
    have limit : j+(width n-1)*q < 2+h*n := by
      apply Nat.lt_of_not_ge
      intro bad
      have bound := Nat.pow_le_pow_right (n := 2) (by decide) bad
      rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul] at bound
      have pow : (count n)^q ≤ (2^(width n-1))^q := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos j)
        apply Nat.le_trans extra.lower
        apply Nat.le_trans _ bound
        rw [Nat.mul_comm n q]
        exact Nat.mul_le_mul_left 4 (Nat.le_trans (copies q n).2 (Nat.pow_le_pow_left b.upper n))
      exact Nat.not_le_of_lt strict ((Nat.pow_le_pow_iff_left (Nat.ne_of_gt b.step)).mp pow)
    rw [Nat.sub_mul,Nat.one_mul] at limit
    omega

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

def stride : Nat := 2^156
def lowerRate : Nat := 57216157749221018529754744805343998775305653451
def upperRate : Nat := 57216157749221018529754744805343998775305653454

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem slopes : Bounds stride lowerRate upperRate := by
  apply Interval.rates (p := 208) (by decide)
  decide +kernel

theorem correction {n : Nat} (ok : 463 ≤ n) : Join stride n biasLo biasHi :=
  join (j := biasLo) (k := biasHi) (q := 2^156) Ratio.square463 (Nat.two_pow_pos _) (by decide) (by decide) ok slopes.step constant

theorem plane {n : Nat} (ok : 463 ≤ n) :
    Plane stride lowerRate upperRate biasLo biasHi n (width n) := by
  apply linear slopes (correction ok)
  have earlier := Register.monotone (i := 4) (j := n) (by omega)
  have distinct : 1 < count 4 := by decide
  have bigger : 1 < count n := Nat.lt_of_lt_of_le distinct earlier
  unfold width
  rw [ite_eq_right (by simp;omega)]
  omega

end RCompress.Container.Tiles.Density
