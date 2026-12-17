import RCompress.Core.StairCount
import Std

namespace RCompress.Stair

/-- Evaluate floor(m*v/t) without forming m*v. -/
def scaled (m v t : Nat) := m*(v/t) + m*(v%t)/t

theorem scaled_eq (m v t : Nat) (pos : 0 < t) : scaled m v t = m*v/t := by
  have e : m*v = m*(v%t) + t*(m*(v/t)) := by
    rw [← Nat.mul_assoc t, Nat.mul_comm t m,Nat.mul_assoc m t,← Nat.mul_add,Nat.mod_add_div]
  rw [scaled,e,Nat.add_mul_div_left _ _ pos,Nat.add_comm]

def small (n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => scaled (n+d+1) (small n d) (d+1)

theorem small_eq (n d : Nat) : small n d = volume n d := by
  induction d with
  | zero => exact (empty _).symm
  | succ d ih => rw [small,ih,scaled_eq _ _ _ (Nat.succ_pos _),volume]

theorem rowMono (d : Nat) {n m : Nat} (low : n ≤ m) :
    volume n d ≤ volume m d := by
  induction d generalizing n m with
  | zero => simp [empty]
  | succ d ih =>
    induction m with
    | zero => rw [show n = 0 by omega];exact Nat.le_refl _
    | succ m last =>
      by_cases endAt : n = m+1
      · rw [endAt];exact Nat.le_refl _
      have prev := last (by omega)
      rw [step];omega

theorem next (n d : Nat) : volume n d ≤ volume n (d+1) := by
  cases n with
  | zero => simp [one]
  | succ n => rw [step];exact Nat.le_add_right ..

theorem colMono (n : Nat) {d e : Nat} (le : d ≤ e) :
    volume n d ≤ volume n e := by
  induction e with
  | zero => rw [show d = 0 by omega];exact Nat.le_refl _
  | succ e ih =>
    by_cases same : d = e+1
    · rw [same];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (next ..)

theorem fits {w cap n d : Nat} (narrow : volume cap 6 < 2^w) (factor : 5*(cap+6) < 2^w)
    (first : n ≤ cap) (second : d < 6) :
    let m := n+d+1
    let v := small n d
    let t := d+1
    m*(v/t) < 2^w ∧ m*(v%t) < 2^w ∧ scaled m v t < 2^w := by
  rw [small_eq]
  have bound := Nat.lt_of_le_of_lt
    (Nat.le_trans (rowMono (d+1) first) (colMono cap (by omega))) narrow
  rw [← small_eq,small,small_eq] at bound
  have remainder := Nat.mod_lt (small n d) (show 0 < d+1 by omega)
  rw [small_eq] at remainder
  have lo := Nat.mul_le_mul (show n+d+1 ≤ cap+6 by omega)
    (show small n d%(d+1) ≤ 5 by rw [small_eq];omega)
  rw [small_eq,Nat.mul_comm (cap+6)] at lo
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right ..) bound,Nat.lt_of_le_of_lt lo factor,bound⟩

end RCompress.Stair
