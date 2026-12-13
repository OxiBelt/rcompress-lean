import RCompress.Algorithms.OctetLift

namespace RCompress.Adler.Recover

theorem factor_bound (i : Nat) (pos : 0 < i) : factor (257-i) < 2^57 := by
  let t := 257-i
  have u : t ≤ 256 := by unfold t;omega
  have a := Nat.add_le_add_left u 1
  have b := Nat.add_le_add_left (Nat.pow_le_pow_left u 2) 1
  have c := Nat.add_le_add_left (Nat.pow_le_pow_left u 4) 1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul a b) c) (by decide +kernel)

theorem lookup_bound (w : Nat) (lim : w ≤ 32768) {i x y z : Nat} (lt : i < 256)
    (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    w*(x+y+z) < 2^25 ∧
    floor i (x+y+z) < 2^17 ∧
    (i*y+256*z) * inverse i < 2^25 := by
  have := Nat.mul_le_mul lim (by omega : x+y+z ≤ 765)
  have bound := band lt hx hy hz
  unfold modulus at bound
  have small : inverse i < 256 := Nat.mod_lt _ (by decide)
  have := Nat.mul_le_mul (by omega : i*y+256*z ≤ 131041) (by omega : inverse i ≤ 255)
  omega

end RCompress.Adler.Recover
