import RCompress.Cost.TripleSpan

namespace RCompress.Adler.Recover

/-- For an odd coefficient, t = 257-i is even and is congruent
    to 1-i. Use (1+t)(1+t²)(1+t⁴) to invert i modulo 256. -/
def factor (t : Nat) := (1+t)*(1+t^2)*(1+t^4)

def inverse (i : Nat) := factor (257-i)%256

theorem geometric {i t : Nat} (eq : i+t = 257) :
    i*factor t+t^8 = 1+256*factor t := by
  unfold factor
  grind

theorem inverts {i : Nat} (lt : i < 256) (odd : i%2 = 1) :
    i * inverse i % 256 = 1 := by
  let t := 257-i
  have h := geometric (show i+t = 257 by unfold t;omega)
  have e : t^8 = (t/2)^8*256 := by
    have double : t = (t/2)*2 := by unfold t;omega
    conv => lhs;rw [double,Nat.mul_pow]
  rw [e,Nat.mul_comm 256] at h
  rw [inverse,Nat.mul_mod_mod]
  exact (Nat.mod_eq_mod_iff (z := 256)).mpr ⟨_,_,h⟩

theorem lowDigit {i y : Nat} (lt : i < 256) (odd : i%2 = 1) (byte : y < 256)
    (z : Nat) : (i*y+256*z)*inverse i%256 = y := by
  rw [← Nat.mod_mul_mod,Nat.add_mul_mod_self_left,Nat.mod_mul_mod,Nat.mul_right_comm,
    ← Nat.mod_mul_mod,inverts lt odd,Nat.one_mul,Nat.mod_eq_of_lt byte]

end RCompress.Adler.Recover
