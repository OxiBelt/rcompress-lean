import RCompress.Prefix.SlotMinimum

namespace RCompress.PrefixCode.Bid
open Dual

def choose (b p f : Nat) := max 1 (min b (p/f).log2)
def atLevel (f k : Nat) := 2^k*f

variable {b p q f k : Nat}

theorem bounds (positive : 0 < b) (p f : Nat) :
    1 ≤ choose b p f ∧ choose b p f ≤ b := by
  unfold choose;omega

theorem selected (pos : 0 < f) (above : 2 ≤ k) :
    k ≤ choose b p f ↔ k ≤ b ∧ atLevel f k ≤ p := by
  have high : k ≤ (p/f).log2 ↔ 2^k ≤ p/f := by
    by_cases empty : p/f = 0
    · rw [empty,Nat.log2_zero];have := Nat.two_pow_pos k;omega
    · exact Nat.le_log2 empty
  rw [Nat.le_div_iff_mul_le pos] at high
  unfold choose atLevel
  omega

theorem mono (pos : 0 < f) (le : p ≤ q) (b : Nat) : choose b p f ≤ choose b q f := by
  by_cases tiny : choose b p f < 2
  · exact Nat.le_trans (show choose b p f ≤ 1 by omega) (Nat.le_max_left ..)
  have high := (selected (b := b) (p := p) pos (Nat.le_of_not_gt tiny)).mp (Nat.le_refl _)
  exact (selected pos (Nat.le_of_not_gt tiny)).mpr ⟨high.1,Nat.le_trans high.2 le⟩

theorem next (pos : 0 < f) (room : choose b p f < b) : p < atLevel f (choose b p f+1) := by
  have := (bounds (by omega : 0 < b) p f).1
  have endAt := selected (b := b) (p := p) pos (by omega : 2 ≤ choose b p f+1)
  omega

theorem scale (le : k ≤ b) (f : Nat) :
    atLevel f k * slots b k = 2^b*f := by
  rw [atLevel,Nat.mul_comm,slots,← Nat.mul_assoc,Nat.pow_sub_mul_pow _ le]

theorem top (pos : 0 < f) (positive : 0 < b) (offer : atLevel f b ≤ p) :
    choose b p f = b := by
  obtain ⟨lo,hi⟩ := bounds positive p f
  by_cases large : 2 ≤ b
  · exact Nat.le_antisymm hi ((selected pos large).mpr ⟨Nat.le_refl _,offer⟩)
  · omega

end RCompress.PrefixCode.Bid
