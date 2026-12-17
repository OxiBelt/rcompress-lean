import RCompress.Algorithms.Reservation.BackwardsPlan
import RCompress.Algorithms.Reservation.ResizeLimit

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p d v k : Nat}

theorem byHorizon (pos : 0 < d) (room : d ≤ factor h p d)
    (span : v ≤ Joint.iterate (factor h p d) d k 0) :
    (path h p d v).length ≤ k := by
  induction k generalizing v with
  | zero =>
    have z := Nat.eq_zero_of_le_zero (show v ≤ 0 from span)
    subst v
    exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact Nat.zero_le _
    rw [Joint.splitSteps _ _ k 1,Joint.iterate,Joint.iterate,Joint.target,
      Nat.le_div_iff_mul_le pos] at span
    rw [splitPath pos room live,List.length_cons]
    exact Nat.succ_le_succ (ih (dominates pos room span))

theorem logarithmic (pos : 0 < d) (room : d < factor h p d) (v : Nat) :
    (path h p d v).length ≤ min v (Joint.depth (factor h p d) d v) :=
  Nat.le_min.mpr ⟨(order pos (Nat.le_of_lt room) v).height,
    byHorizon pos (Nat.le_of_lt room) (Joint.cover pos room v)⟩

theorem halve (pos : 0 < d) (fast : 2*d ≤ factor h p d) (live : 0 < v) :
    2 * parent h p d v < v := by
  have lt := (contract pos (by omega : d ≤ factor h p d) live).1
  have low := Nat.mul_le_mul_left (parent h p d v) fast
  apply Nat.lt_of_mul_lt_mul_right (a := d)
  grind

theorem binary (pos : 0 < d) (fast : 2*d ≤ factor h p d) (le : v < 2^k) :
    (path h p d v).length ≤ k := by
  induction k generalizing v with
  | zero =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show v < 1 from le))
    subst v;exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact Nat.zero_le _
    rw [splitPath pos (by omega : d ≤ factor h p d) live,List.length_cons]
    have := halve pos fast live
    rw [Nat.pow_succ] at le
    exact Nat.succ_le_succ (ih (by omega))

end Inverse

end RCompress.LZ.Reservation
