import RCompress.Formats.Zstd.FSE.Description

namespace RCompress.Zstd.FSE
open Wire

variable {bs : Bits} {n x : Nat}

theorem zeroGroups (ok : ZeroRun n bs) :
    ∃ k, 0 < k ∧ bs.length = 2*k ∧ n+1 ≤ 3*k := by
  induction ok with
  | last h field =>
    obtain ⟨_,rfl⟩ := field_iff.mp field
    exact ⟨1,by decide,low_length ..,by omega⟩
  | next field _ ih =>
    obtain ⟨_,rfl⟩ := field_iff.mp field
    obtain ⟨k,_,len,cap⟩ := ih
    exact ⟨k+1,by omega,by rw [List.length_append,low_length];omega,by omega⟩

structure FieldUse (n x bits : Nat) : Prop where
  one : 1 ≤ bits
  two : 2 ≤ n → 2 ≤ bits
  skip : x = 1 → 2 ≤ bits
  small : 4 ≤ n → 3 ≤ bits ∨ 2 ≤ n-(frequency x).natAbs
  large : 32 ≤ n → 6 ≤ bits ∨ 5 ≤ bits ∧ 4 ≤ n-(frequency x).natAbs

theorem fieldUse (pos : 0 < n) (ok : BoundedField (n+1) x bs) :
    FieldUse n x bs.length := by
  obtain ⟨_,rfl⟩ := (bounded_encoding (by omega)).mp ok
  let w := (n+1).log2
  have a : 1 ≤ w := by
    apply Nat.le_of_not_gt;intro lt
    have := (Nat.log2_lt (by omega : n+1 ≠ 0)).mp lt;omega
  have b : 4 ≤ n → 2 ≤ w := by
    intro bound;apply Nat.le_of_not_gt;intro lt
    have := (Nat.log2_lt (by omega : n+1 ≠ 0)).mp lt;omega
  have c : 32 ≤ n → 5 ≤ w := by
    intro bound;apply Nat.le_of_not_gt;intro lt
    have := (Nat.log2_lt (by omega : n+1 ≠ 0)).mp lt;omega
  rw [putBound];split
  next short =>
    rw [low_length]
    have charge : x + (n+2) < 2*2^w := by
      unfold cutoff half at short;unfold w;omega
    have aa : w ≤ 1 → 2^w ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2)
    have mass : (frequency x).natAbs ≤ max 1 (x-1) := by
      cases x with
      | zero => decide
      | succ x =>
        rw [show frequency (x+1) = (x : Int) by simp [frequency],Int.natAbs_natCast];omega
    have small : w ≤ 2 → 2^w ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2)
    have large : w ≤ 5 → 2^w ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2)
    change FieldUse n x w
    constructor
    · exact a
    · intro h;by_cases z : w ≤ 1
      · have := aa z;omega
      · omega
    · intro h;by_cases z : w ≤ 1
      · have := aa z;omega
      · omega
    · intro h;by_cases z : w ≤ 2
      · have := small z;omega
      · omega
    · intro h;have := c h;by_cases z : w ≤ 5
      · have := large z;omega
      · omega
  next =>
    split <;> rw [List.length_append,low_length,List.length_singleton] <;>
      change FieldUse n x (w+1) <;> constructor <;> grind

end RCompress.Zstd.FSE
