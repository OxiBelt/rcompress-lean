import Init

namespace RCompress.Online

/-- Extra cost over running every eligible group at the bulk price.
    D is the saving per group, A the one-time setup. The policy buys
    on seeing eligible group t+1. -/
def excess (A D t m : Nat) := if m ≤ t then D*m else D*t + A
def oracle (A D m : Nat) := min A (D*m)

structure Bound where
  numerator : Nat
  denominator : Nat
  deriving Repr,BEq

def Bound.le (a b : Bound) := a.numerator * b.denominator ≤ b.numerator * a.denominator

def rate (A D t : Nat) : Bound := ⟨D*t + A,oracle A D (t+1)⟩

variable {A D s t : Nat}

theorem positive (a : 0 < A) (d : 0 < D) (t : Nat) : 0 < (rate A D t).denominator :=
  Nat.lt_min.mpr ⟨a,Nat.mul_pos d (Nat.zero_lt_succ _)⟩

theorem lower (A D t m : Nat) : oracle A D m ≤ excess A D t m := by
  unfold oracle excess;split <;> omega

theorem guarantee (A D t m : Nat) :
    excess A D t m * (rate A D t).denominator ≤
      oracle A D m * (rate A D t).numerator := by
  simp only [excess,rate,oracle]
  split
  next short =>
    have le := Nat.mul_le_mul_left D short
    by_cases bound : D*m ≤ A
    · rw [Nat.min_eq_right bound]
      apply Nat.mul_le_mul_left;omega
    · rw [Nat.min_eq_left (by omega : A ≤ D*m),Nat.mul_comm A]
      apply Nat.mul_le_mul <;> omega
  next long =>
    rw [Nat.mul_comm _ (D*t+A)]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left D (show t+1 ≤ m by omega)
    omega

theorem attained (A D t : Nat) :
    excess A D t (t+1) = (rate A D t).numerator ∧
    oracle A D (t+1) = (rate A D t).denominator := by
  simp [excess,rate];omega

theorem left (ts : t ≤ s) (small : D*(s+1) ≤ A) :
    (rate A D s).le (rate A D t) := by
  have earlier := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ ts)) small
  have room : D ≤ A := Nat.le_trans (Nat.le_mul_of_pos_right D (Nat.zero_lt_succ s)) small
  have form (k : Nat) : D*k+A = D*(k+1)+(A-D) := by rw [Nat.mul_succ];omega
  simp only [Bound.le,rate,oracle,Nat.min_eq_right earlier,Nat.min_eq_right small,form s,form t]
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (D*(s+1))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ ts))) _

theorem right (ts : s ≤ t) (large : A ≤ D*(s+1)) :
    (rate A D s).le (rate A D t) := by
  have later := Nat.le_trans large (Nat.mul_le_mul_left _ (Nat.succ_le_succ ts))
  simp only [Bound.le,rate,oracle,Nat.min_eq_left later,Nat.min_eq_left large]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left D ts) _)

theorem chooseTwo (d : 0 < D) (A t : Nat) :
    (rate A D (A/D-1)).le (rate A D t) ∨ (rate A D (A/D)).le (rate A D t) := by
  by_cases h : t < A/D
  · apply Or.inl
    apply left (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ A/D by omega)]
    exact Nat.mul_div_le _ _
  · apply Or.inr
    apply right (by omega)
    rw [Nat.mul_comm]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self _))

end RCompress.Online
