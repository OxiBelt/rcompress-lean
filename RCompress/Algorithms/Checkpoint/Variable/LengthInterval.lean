import RCompress.Core.Bytes

namespace RCompress.LZ.Checkpoint.Variable

/-- The consecutive range for byte strings of length s+d starts after
    every shorter admitted string and excludes all lengths below s. -/
def radix (n : Nat) := 2^(8*n)
def offset (s : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => offset s d + radix (s+d)

def count (s d : Nat) := offset s (d+1)
def number (s : Nat) (x : Bytes) := offset s (x.length-s) + Wire.value (Wire.unpack x)

theorem positive (n : Nat) : 0 < radix n := Nat.two_pow_pos _
theorem step (s d : Nat) : offset s d < offset s (d+1) := by
  rw [offset]
  have := positive (s+d)
  omega

theorem mono (s : Nat) {i j : Nat} (le : i ≤ j) : offset s i ≤ offset s j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (step s j))

variable {s d : Nat} {x : Bytes}

theorem atLength (low : s ≤ x.length) :
    offset s (x.length-s) ≤ number s x ∧ number s x < count s (x.length-s) := by
  have bound := Wire.value_bound (Wire.unpack x)
  rw [Wire.unpack_length] at bound
  rw [number,count,offset,Nat.add_sub_of_le low,radix]
  omega

theorem within (low : s ≤ x.length) (high : x.length ≤ s+d) :
    number s x < count s d :=
  Nat.lt_of_lt_of_le (atLength low).2 (mono _ (by omega : x.length-s+1 ≤ d+1))

theorem separate {y : Bytes} (low : s ≤ x.length) (lt : x.length < y.length) :
    number s x < number s y := by
  have b : count s (x.length-s) ≤ offset s (y.length-s) :=
    mono _ (by omega : x.length-s+1 ≤ y.length-s)
  exact Nat.lt_of_lt_of_le (atLength low).2
    (Nat.le_trans b (atLength (by omega : s ≤ y.length)).1)

end RCompress.LZ.Checkpoint.Variable
