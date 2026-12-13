import RCompress.Cost.TripleSpan

namespace RCompress.Adler.Recover

theorem close {x y z a b c i k : Nat} (top : i ≤ k) (bound : k ≤ 256)
    (sum : x+y+z = a+b+c) (hy : y < 256) (hz : z < 256) (ha : a < 256) :
    i*y+k*z - (i*b+k*c) ≤ 65280 := by
  have distance : (y-b)+(z-c) ≤ 255 := by omega
  have e := Nat.mul_le_mul_left k distance
  have s := Nat.mul_le_mul_right (y-b) top
  have limit := Nat.mul_le_mul_right 255 bound
  rw [Nat.mul_add,Nat.mul_sub k z c] at e
  rw [Nat.mul_sub i y b] at s
  have other := Nat.mul_sub i y b
  omega

theorem equalResidue {w i k x y z a b c : Nat} (top : i ≤ k) (bound : k ≤ 256)
    (hx : x < 256) (hy : y < 256) (hz : z < 256) (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (same : code w i k x y z = code w i k a b c) :
    x+y+z = a+b+c ∧ i*y+k*z = i*b+k*c := by
  simp only [code,Prod.mk.injEq,modulus] at same
  have sum : x+y+z = a+b+c := by omega
  have a1 := close top bound sum hy hz ha
  have a2 := close top bound sum.symm hb hc hx
  have normal (x y z : Nat) :
      w*x+(w+i)*y+(w+k)*z = w*(x+y+z)+(i*y+k*z) := by grind
  rw [normal x y z,normal a b c,sum] at same
  omega

theorem isOdd {i : Nat} (odd : i%2 = 1) : Nat.Coprime 256 i := by
  have two : Nat.Coprime 2 i := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec,odd]
    rfl
  exact two.pow_left 8

theorem dig {i y z b c : Nat} (odd : i%2 = 1)
    (hy : y < 256) (eq : i*y+256*z = i*b+256*c) : y ≤ b := by
  have dvd : 256 ∣ i*(y-b) := by
    rw [Nat.mul_sub,show i*y-i*b = 256*(c-z) by rw [Nat.mul_sub];omega]
    exact Nat.dvd_mul_right ..
  have le := (isOdd odd).dvd_of_dvd_mul_left dvd
  by_cases lt : b < y
  · have := Nat.le_of_dvd (by omega : 0 < y-b) le
    omega
  · omega

theorem atWidth (w : Nat) {i : Nat} (pos : 0 < i) (less : i < 256) :
    Good w i 256 ↔ i%2 = 1 := by
  refine ⟨parity pos less,?_⟩
  intro odd x y z a b c hx hy hz ha hb hc same
  obtain ⟨e,m⟩ := equalResidue (Nat.le_of_lt less) (Nat.le_refl 256) hx hy hz ha hb hc same
  have key := Nat.le_antisymm (dig odd hy m) (dig odd hb m.symm)
  subst b
  omega

end RCompress.Adler.Recover
