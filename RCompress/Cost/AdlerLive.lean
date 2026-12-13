import RCompress.Cost.AdlerWeight

namespace RCompress.Adler

variable {d q r n : Nat}

theorem part_le (live : r < d) (eq : r+d*q = n) : r*(q+1) ≤ n := by
  have := Nat.mul_le_mul_right q (Nat.le_of_lt live)
  rw [Nat.mul_succ];omega

theorem square (q : Nat) : triangle q ≤ q*q := by
  have pos : q ≤ q*q := by
    by_cases h : q = 0
    · simp [h]
    · exact Nat.le_mul_of_pos_left q (by omega)
  have t := twice q
  rw [Nat.mul_succ] at t
  omega

theorem blockWeight {v : Nat} (small : v ≤ 255*d) (eq : r+d*q = n) :
    d*triangle q*v ≤ 255*(n*n) := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left d (square q)) small)
  have e : d*(q*q)*(255*d) = 255*((d*q)*(d*q)) := by grind
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem actual {x y : Pair} (pos : 0 < d) (hi : n ≤ 258)
    (a : Reduced x) (b : Reduced y) (c : y.a ≤ 255*d) :
    let z := advance x y (n/d) (weight d (n/d) (n%d))
    z.a < 2^25 ∧ z.b < 2^26 := by
  have q : n/d+1 ≤ 259 := by have := Nat.div_le_self n d;omega
  have cross := part_le (Nat.mod_lt n pos) (Nat.mod_add_div n d)
  have t := blockWeight c (Nat.mod_add_div n d)
  unfold Reduced modulus at a b
  have := Nat.mul_le_mul q (show y.a ≤ 65520 by omega)
  have := Nat.mul_le_mul q (show y.b ≤ 65520 by omega)
  have := Nat.mul_le_mul (Nat.le_trans cross hi) (show y.a ≤ 65520 by omega)
  have := Nat.mul_le_mul hi hi
  dsimp only [advance,weight]
  rw [Nat.add_mul (n%d*_)]
  omega

theorem deltaBound (s : Pair) (xs : Bytes) :
    (diff (reduce s) (reduce (raw s xs))).a ≤ 255*xs.length := by
  rw [delta]
  have le := (raw_bound zero xs).1
  rw [zero,Nat.zero_add] at le
  exact Nat.le_trans (Nat.mod_le ..) le

end RCompress.Adler
