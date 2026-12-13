import RCompress.Cost.ResidualCap

namespace RCompress.Adler.Recover

/-- All message-dependent side information other than the Adler
    identifier must fit in b bits. The pair is exactly decoded. -/
theorem withBits {n b : Nat} (dict : BitVec n → Bytes) (side : BitVec n → Nat)
    (limit : ∀ i, side i < 2^b)
    (read : Nat → Nat → BitVec n)
    (ok : ∀ i, read (digest (dict i)) (side i) = i) : n ≤ b+31 := by
  have less (i : BitVec n) : digest (dict i) < 2^32-1 := by
    obtain ⟨a,d⟩ := reduced (dict i)
    unfold digest value
    unfold modulus at a d
    omega
  let encode (i : BitVec n) := digest (dict i)+(2^32-1)*side i
  have inj (i j : BitVec n) (same : encode i = encode j) : i = j := by
    have := less i
    have := less j
    unfold encode at same
    have a : digest (dict i) = digest (dict j) := by omega
    have s : side i = side j := by omega
    exact (ok i).symm.trans (by rw [a,s,ok])
  have small (i : BitVec n) : encode i < (2^32-1)*2^b := by
    have := less i
    have := limit i
    unfold encode;omega
  have cap : 2^n ≤ (2^32-1)*2^b := (Numbering.word n).minimum encode inj _ small
  have short : (2^32-1)*2^b < 2^(32+b) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  by_cases big : 32+b ≤ n
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) big;omega
  · omega

theorem withBytes {m k : Nat} (dict : BitVec (8*m) → Bytes) (side : BitVec (8*m) → Nat)
    (limit : ∀ i, side i < 2^(8*k))
    (read : Nat → Nat → BitVec (8*m))
    (ok : ∀ i, read (digest (dict i)) (side i) = i) : m ≤ k+3 := by
  have := withBits dict side limit read ok
  omega

end RCompress.Adler.Recover
