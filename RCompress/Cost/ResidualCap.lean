import RCompress.Algorithms.AdlerQuick
import RCompress.Core.Numbering

namespace RCompress.Adler.Recover

/-- An exact fixed-size message is recoverable from a dictionary
    checksum, with no other information depending on the message. -/
theorem atMost {n : Nat} (form : BitVec n → Bytes) (read : Nat → BitVec n)
    (ok : ∀ x, read (digest (form x)) = x) : n ≤ 31 := by
  have bound (x : BitVec n) : digest (form x) < 2^32-1 := by
    obtain ⟨a,b⟩ := reduced (form x)
    unfold digest value
    unfold modulus at a b
    omega
  have eq := (Numbering.word n).minimum (fun x => digest (form x))
    (fun x y e => (ok x).symm.trans ((congrArg read e).trans (ok y))) _ bound
  change 2^n ≤ 2^32-1 at eq
  by_cases bad : 32 ≤ n
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  · omega

end RCompress.Adler.Recover
