import RCompress.Formats.Brotli.Distance

namespace RCompress.Brotli.Distances

def weight (y : Nat) := (3+y%2)*2^(y/2+1)
def edge (q : Nat) := 2*q-1

variable {q y : Nat}

theorem below (lt : y < edge q) : weight y ≤ 3*2^q := by
  unfold edge at lt
  unfold weight
  by_cases mid : y / 2 + 1 = q
  · rw [mid,show y%2 = 0 by omega,Nat.add_zero]
    exact Nat.le_refl _
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show y/2+1+1 ≤ q by omega)
    rw [Nat.pow_succ] at le
    have top := Nat.mul_le_mul_right (2^(y/2+1)) (show 3+y%2 ≤ 4 by omega)
    omega

theorem after (lt : edge q < y) : 6*2^q ≤ weight y := by
  unfold edge at lt
  unfold weight
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show q+1 ≤ y/2+1 by omega)
  rw [Nat.pow_succ] at le
  have low := Nat.mul_le_mul_right (2^(y/2+1)) (show 3 ≤ 3+y%2 by omega)
  omega

theorem at_edge (pos : 0 < q) : weight (edge q) = 4*2^q := by
  rw [weight,edge,show (2*q-1)%2 = 1 by omega,show (2*q-1)/2+1 = q by omega]

theorem crossing {scale direct rem : Nat} (wide : 256 ≤ 2^q)
    (low : 0 < scale) (cap : scale ≤ 8) (d : direct ≤ 120) (r : rem < scale) :
    weight y*scale + rem + direct + 5 ≤ 4*2^q*scale + 5*scale ↔
      y*scale + rem < edge q*scale + min scale (5*scale-direct-4) := by
  have pos : 0 < q := by
    by_cases z : q = 0
    · simp [z] at wide
    · omega
  have big := Nat.le_mul_of_pos_right (2^q) low
  by_cases lower : y < edge q
  · have next := Nat.mul_le_mul_right scale lower
    rw [Nat.succ_mul] at next
    have cheap := Nat.mul_le_mul_right scale (below lower)
    rw [Nat.mul_assoc] at cheap
    rw [Nat.mul_assoc 4]
    omega
  by_cases higher : edge q < y
  · have bad := Nat.mul_le_mul_right scale higher
    rw [Nat.succ_mul] at bad
    have cost := Nat.mul_le_mul_right scale (after higher)
    rw [Nat.mul_assoc] at cost
    rw [Nat.mul_assoc 4]
    omega
  have eq : y = edge q := by omega
  rw [eq,at_edge pos];omega

end RCompress.Brotli.Distances
