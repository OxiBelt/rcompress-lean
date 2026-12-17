import RCompress.Formats.Brotli.Segmentation.PopulationCounts

namespace RCompress.Brotli.Segment

namespace Joint

/-- A bit field of span s at ordinal k, with the first field low. -/
def field (s k m : Nat) := (m >>> (s*k)) % 2^s

def Room (s a b : Nat) := ∀ k, field s k a+field s k b < 2^s

theorem bits {s k m i : Nat} :
    (field s k m).testBit i ↔ i < s ∧ m.testBit (s*k+i) := by
  simp [field,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]

theorem shifted {s a b : Nat} (fits : Room s a b) (k : Nat) :
    (a+b) >>> (s*k) = (a >>> (s*k)) + (b >>> (s*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have small := fits k
    unfold field at small
    simp only [Nat.mul_succ,Nat.shiftRight_add,ih]
    rw [Nat.shiftRight_eq_div_pow _ s,Nat.shiftRight_eq_div_pow _ s,
      Nat.shiftRight_eq_div_pow _ s,Nat.add_div (Nat.two_pow_pos s),
      ite_eq_right (Nat.not_le_of_gt small),Nat.add_zero]

theorem parallel {s a b : Nat} (fits : Room s a b) (k : Nat) :
    field s k (a+b) = field s k a+field s k b := by
  unfold field
  rw [shifted fits,Nat.add_mod]
  exact Nat.mod_eq_of_lt (fits k)

theorem halfSpace {s : Nat} (positive : 0 < s) :
    2^s+2^s ≤ 2^(s+s) := by
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s+1 ≤ s+s)
  rw [Nat.pow_succ,Nat.mul_two] at step
  exact step

theorem packed {a b s : Nat} (pos : 0 < s)
    (left : ∀ i, field (s+s) i a < 2^s) (right : ∀ i, field (s+s) i b < 2^s) :
    Room (s+s) a b := by
  intro i
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add (left i) (right i)) (halfSpace pos)

theorem spill : field 4 1 (15+1) ≠ field 4 1 15 + field 4 1 1 := by decide +kernel

end Joint

end RCompress.Brotli.Segment
