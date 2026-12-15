import RCompress.Prefix.FirstPrice

namespace RCompress.PrefixCode.Bid

variable {b p q f : Nat} {xs : List Nat}

theorem probes (source : Source b xs) :
    (find b xs).2 ≤ b + (peak xs).log2 + 1 := by
  have raw := (found source).probes
  have pos := (highest source).1
  have big : 0 < atLevel (peak xs) b := Nat.mul_pos (Nat.two_pow_pos _) pos
  rw [Nat.max_eq_right (by omega : 1 ≤ 2 * atLevel (peak xs) b)] at raw
  have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := peak xs)) (Nat.two_pow_pos b)
  have le : 2^(find b xs).2 < 2^(b+(peak xs).log2+1+1) := by
    refine Nat.lt_of_le_of_lt raw ?_
    rw [Nat.pow_succ,Nat.add_assoc b, Nat.pow_add]
    unfold atLevel
    rw [Nat.mul_comm 2]
    omega
  exact Nat.le_of_not_gt fun gt => Nat.not_lt_of_le
    (Nat.pow_le_pow_right (by decide) gt) le

theorem scans (source : Source b xs) :
    (find b xs).2*xs.length ≤ (b+(peak xs).log2+1)*xs.length :=
  Nat.mul_le_mul_right _ (probes source)

def shift (p f : Nat) := p.log2-f.log2

theorem needed (pos : 0 < f) (many : 0 < q) :
    q ≤ (p/f).log2 ↔ atLevel f q ≤ p := by
  have eq : q ≤ (p/f).log2 ↔ 2^q ≤ p/f := by
    by_cases small : p/f = 0
    · rw [small,Nat.log2_zero];have := Nat.two_pow_pos q;omega
    · exact Nat.le_log2 small
  exact eq.trans (Nat.le_div_iff_mul_le pos)

theorem range (pos : 0 < f) (p : Nat) :
    (p/f).log2 ≤ shift p f ∧ shift p f ≤ (p/f).log2+1 := by
  by_cases empty : p = 0
  · subst p;simp [shift]
  constructor
  · by_cases above : 0 < (p/f).log2
    · have cap : atLevel f (p/f).log2 ≤ p := (needed pos above).mp (Nat.le_refl _)
      have inner : 2^((p/f).log2+f.log2) ≤ p := by
        rw [Nat.pow_add]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt pos))) cap
      have := (Nat.le_log2 empty).mpr inner
      unfold shift;omega
    · omega
  · by_cases large : 1 < shift p f
    · have le : shift p f - 1 + (f.log2+1) = p.log2 := by unfold shift at *;omega
      have high : atLevel f (shift p f-1) ≤ p := by
        have := Nat.mul_le_mul_left (2^(shift p f-1)) (Nat.le_of_lt (Nat.lt_log2_self (n := f)))
        rw [← Nat.pow_add,le] at this
        exact Nat.le_trans this (Nat.log2_self_le (by omega))
      have := (needed pos (by omega : 0 < shift p f-1)).mpr high
      omega
    · omega

end RCompress.PrefixCode.Bid
