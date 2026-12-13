import RCompress.Cost.UnknownRuns

namespace RCompress.Online

variable {x y z : Bound} {A D s t m : Nat}

theorem Bound.trans (first : x.le y) (second : y.le z) (pos : 0 < y.denominator) :
    x.le z := by
  unfold Bound.le at *
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = x.numerator*y.denominator*z.denominator := by ac_rfl
    _ ≤ y.numerator*x.denominator*z.denominator := Nat.mul_le_mul_right _ first
    _ = y.numerator*z.denominator*x.denominator := by ac_rfl
    _ ≤ z.numerator*y.denominator*x.denominator := Nat.mul_le_mul_right _ second
    _ = _ := by ac_rfl

def threshold (A D : Nat) :=
  let q := A/D
  if decide ((rate A D (q-1)).numerator * (rate A D q).denominator ≤
      (rate A D q).numerator * (rate A D (q-1)).denominator) then q-1 else q

theorem minimax (a : 0 < A) (d : 0 < D) (t : Nat) :
    (rate A D (threshold A D)).le (rate A D t) := by
  have lo := positive a d
  dsimp only [threshold];split
  next earlier =>
    have less : (rate A D (A/D-1)).le (rate A D (A/D)) := by
      unfold Bound.le;exact of_decide_eq_true earlier
    exact (chooseTwo d A t).elim id (fun second => Bound.trans less second (lo _))
  next later =>
    have less : (rate A D (A/D)).le (rate A D (A/D-1)) :=
      Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr later)))
    exact (chooseTwo d A t).elim (fun first => Bound.trans less first (lo _)) id

theorem strict (a : 0 < A) (d : 0 < D) :
    let r := rate A D (threshold A D)
    r.numerator < 2*r.denominator := by
  let t := (A-1)/D
  have below : D*t < A := by have : D*t ≤ A-1 := Nat.mul_div_le ..;omega
  have above : A ≤ D*(t+1) := by
    have high := (Nat.div_lt_iff_lt_mul d).mp (Nat.lt_succ_self t)
    rw [Nat.mul_comm,Nat.succ_eq_add_one] at high;omega
  have cap : (rate A D t).numerator < 2*(rate A D t).denominator := by
    simp only [rate,oracle,Nat.min_eq_left above];omega
  have opt := minimax a d t
  dsimp only
  apply Nat.lt_of_mul_lt_mul_right (a := (rate A D t).denominator)
  calc
    _ ≤ (rate A D t).numerator * (rate A D (threshold A D)).denominator := opt
    _ < 2*(rate A D t).denominator*(rate A D (threshold A D)).denominator :=
      Nat.mul_lt_mul_of_pos_right cap (positive a d _)
    _ = _ := by ac_rfl

theorem ratio (a : 0 < A) (d : 0 < D) (m : Nat) :
    excess A D (threshold A D) m ≤ 2*oracle A D m := by
  let q := threshold A D
  have cap := strict a d
  apply Nat.le_of_mul_le_mul_right _ (positive a d q)
  exact Nat.le_trans (guarantee ..)
    (by rw [Nat.mul_comm 2,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_of_lt cap))

end RCompress.Online
