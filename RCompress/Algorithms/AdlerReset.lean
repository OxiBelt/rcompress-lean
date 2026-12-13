import RCompress.Algorithms.AdlerQuick

namespace RCompress.Adler

/-- Remove a prefix's checksum. The suffix begins at (1,0), even if
    the decoder can still read the preceding bytes as a dictionary. -/
def reset (p s : Pair) (n : Nat) :=
  let t := diff p s
  reduce ⟨1+t.a,t.b+(n%modulus)*difference 1 p.a⟩

theorem shiftOne (a : Nat) : (a+difference 1 (a%modulus))%modulus = 1 := by
  unfold difference modulus
  split <;> omega

theorem corrected (a b n : Nat) :
    ((b+n*a)%modulus + (n%modulus)*difference 1 (a%modulus))%modulus =
      (b+n)%modulus := by
  rw [Nat.mod_add_mod,← Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_mod_mod,
    Nat.add_assoc,← Nat.mul_add,← Nat.add_mod_mod,← Nat.mul_mod_mod,shiftOne,
    Nat.mul_one,Nat.add_mod_mod]

theorem restore (h xs : Bytes) :
    reset (run start h) (run start (h++xs)) xs.length = run start xs := by
  have eq (zs : Bytes) : run start zs = reduce (raw start zs) := (defer start _).symm
  rw [eq,eq (h++xs),eq xs,raw_append,reset,delta,combine_raw start xs]
  simp only [reduce,combine,gain,start,Nat.zero_add,Nat.mul_one,corrected,Nat.add_mod_mod]

theorem liveProduct {p : Pair} (ok : Reduced p) (n : Nat) :
    (n%modulus)*difference 1 p.a ≤ 65520*65520 := by
  have := difference_lt ok.1 (by decide : 1 < modulus)
  have := Nat.mod_lt n (by decide : 0 < modulus)
  unfold modulus at *
  apply Nat.mul_le_mul <;> omega

end RCompress.Adler
