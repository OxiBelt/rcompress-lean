import RCompress.Algorithms.Checkpoint.Variable.LengthInterval

namespace RCompress.LZ.Checkpoint.Variable

theorem nextRadix (n : Nat) : radix (n+1) = 256 * radix n := by
  rw [radix,radix,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]

theorem countStep (s d : Nat) : count s (d+1) = count s d + radix (s+(d+1)) := by
  rw [count,offset,count]

theorem exactCount (s d : Nat) :
    255 * count s d + radix s = radix (s+d+1) := by
  induction d with
  | zero =>
    rw [count,offset,offset,Nat.zero_add,Nat.add_zero,nextRadix]
    omega
  | succ d ih =>
    rw [countStep,show s+(d+1) = s+d+1 by omega,nextRadix (s+d+1)]
    omega

theorem bounds (s d : Nat) :
    radix (s+d) ≤ count s d ∧ count s d + 1 ≤ 2*radix (s+d) ∧
    (radix (s+d) < count s d ↔ 0 < d) := by
  have eq := exactCount s d
  rw [nextRadix] at eq
  have pos := positive (s+d)
  have small := positive s
  have branch : radix (s+d) < count s d ↔ 0 < d := by
    cases d with
    | zero => simp [count,offset]
    | succ d =>
      have prev := positive (s+d)
      rw [countStep,count,offset]
      omega
  rw [branch]
  rw [count,offset] at eq ⊢
  omega

def width (s d : Nat) := 8*(s+d) + if d = 0 then 0 else 1

theorem leastBits (s d b : Nat) : count s d ≤ 2^b ↔ width s d ≤ b := by
  have lo := (bounds s d).1
  have hi := (bounds s d).2.1
  have strict := (bounds s d).2.2
  unfold radix at *
  by_cases zero : d = 0
  · subst d
    simp [width,count,offset,radix,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  · rw [width,ite_eq_right zero]
    constructor
    · intro fit
      have gt := Nat.lt_of_lt_of_le (strict.mpr (by omega)) fit
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp gt
    · intro room
      apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) room)
      rw [Nat.pow_succ,Nat.mul_comm]
      omega

end RCompress.LZ.Checkpoint.Variable
