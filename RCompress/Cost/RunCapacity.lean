import RCompress.Formats.Brotli.RunDigits

namespace RCompress.Brotli.Run

/-- Largest cumulative repeat count with a given number of consecutive
    repeat symbols. Zero denotes an empty chain. -/
def capacity (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r*(capacity r n-2)+r+2

variable {r n k : Nat} {ds : List Nat}

theorem first (r : Nat) : capacity r 1 = r+2 := by simp [capacity]

theorem ge (r : Nat) (pos : 0 < k) : r+2 ≤ capacity r k := by
  cases k with
  | zero => contradiction
  | succ k => rw [capacity];omega

theorem step (hr : 2 ≤ r) (p : Nat) :
    capacity r p + (r+2) ≤ capacity r (p+1) := by
  by_cases empty : p = 0
  · subst p;rw [first,capacity,Nat.zero_add];exact Nat.le_refl _
  have big := ge r (show 0 < p by omega)
  have enough := Nat.mul_le_mul_right (capacity r p-2) hr
  rw [capacity];omega

theorem monotone (hr : 2 ≤ r) (le : k ≤ n) : capacity r k ≤ capacity r n := by
  induction n with
  | zero => rw [show k=0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases same : k = n+1
    · rw [same];exact Nat.le_refl _
    have := ih (by omega)
    have := step hr n;omega

theorem pool (hr : 2 ≤ r) (p q : Nat) :
    capacity r p + capacity r q ≤ capacity r (p+q) := by
  induction q with
  | zero => simp [capacity]
  | succ q ih =>
    by_cases empty : q = 0
    · subst q;rw [first];exact step hr _
    have enough := ge r (show 0 < q by omega)
    have grow := Nat.mul_le_mul_left r
      (show capacity r p + (capacity r q-2) ≤ capacity r (p+q)-2 by omega)
    rw [Nat.mul_add] at grow
    have le := Nat.le_mul_of_pos_left (capacity r p) (show 0 < r by omega)
    rw [capacity.eq_2 r q,← Nat.add_assoc p q 1,capacity.eq_2 r (p+q)]
    omega

theorem upper (ok : Digits r ds n) : n ≤ capacity r ds.length := by
  induction ok with
  | first h => rw [List.length_singleton,first];omega
  | more _ lt ih =>
    rw [List.length_append,List.length_singleton,capacity]
    have le := Nat.mul_le_mul_left r (Nat.sub_le_sub_right ih 2)
    omega

theorem few (hr : 2 ≤ r) (lo : 3 ≤ n) (room : n ≤ capacity r k) :
    (digits r n).length ≤ k := by
  induction k generalizing n with
  | zero => rw [capacity] at room;omega
  | succ k ih =>
    rw [digits]
    split
    · simp
    next large =>
      have pos : 0 < r := by omega
      have q := (Nat.le_div_iff_mul_le pos).mpr (by simp;omega : 1*r ≤ n-3)
      have enough : (n-3)/r+2 ≤ capacity r k := by
        rw [capacity] at room
        have small : (n-3)/r < capacity r k-2+1 := by
          rw [Nat.div_lt_iff_lt_mul pos,Nat.add_mul,Nat.one_mul,Nat.mul_comm (capacity r k-2)]
          omega
        omega
      rw [List.length_append,List.length_singleton]
      exact Nat.succ_le_succ (ih (by omega) enough)

theorem depth_iff (hr : 2 ≤ r) (lo : 3 ≤ n) :
    (digits r n).length ≤ k ↔ n ≤ capacity r k :=
  ⟨fun le => Nat.le_trans (upper (digits_spec hr n lo)) (monotone hr le),few hr lo⟩

end RCompress.Brotli.Run
