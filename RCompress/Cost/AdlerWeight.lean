import RCompress.Algorithms.AdlerDelta

namespace RCompress.Adler

variable {d n q r : Nat}

theorem expression (equation : r+d*q = n) :
    2*weight d q r = (q+1)*(n+r) := by
  have := twice q
  unfold weight
  grind

theorem moment_le (pos : 0 < d) (equation : r+d*q = n) :
    weight d q r ≤ triangle n := by
  have le : q ≤ d*q := by simpa using Nat.mul_le_mul_right q pos
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le (show q ≤ n by omega)
  have larger := Nat.mul_le_mul_left (q+1) (Nat.add_le_add_left (show r ≤ u by omega) n)
  have cmp : (q+1)*(n+u) ≤ n*(n+1) := by
    have good : u ≤ u*u := by
      by_cases z : u = 0
      · simp [z]
      · exact Nat.le_mul_of_pos_left u (by omega)
    have eq : (q+1)*(n+u)+u*u = n*(n+1)+u := by rw [eu];grind
    omega
  have := expression equation
  have := twice n
  omega

def Reduced (z : Pair) := z.a < modulus ∧ z.b < modulus

theorem difference_lt {s t : Nat} (a : s < modulus) (b : t < modulus) :
    difference t s < modulus := by
  unfold difference;split <;> omega

theorem diff_lt {s t : Pair} (a : Reduced s) (b : Reduced t) : Reduced (diff s t) :=
  ⟨difference_lt a.1 b.1,difference_lt a.2 b.2⟩

theorem wordLimit {x y : Pair} (pos : 0 < d) (hi : n ≤ 258) (a : Reduced x) (b : Reduced y) :
    let z := advance x y (n/d) (weight d (n/d) (n%d))
    z.a < 2^32 ∧ z.b < 2^32 := by
  have w := moment_le pos (Nat.mod_add_div n d)
  have lim := Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)
  have := twice n
  have q : n/d+1 ≤ 259 := by have := Nat.div_le_self n d;omega
  have m : weight d (n/d) (n%d) ≤ 33411 := by omega
  unfold Reduced modulus at a b
  have := Nat.mul_le_mul q (show y.a ≤ 65520 by omega)
  have := Nat.mul_le_mul q (show y.b ≤ 65520 by omega)
  have := Nat.mul_le_mul m (show y.a ≤ 65520 by omega)
  dsimp only [advance]
  omega

end RCompress.Adler
