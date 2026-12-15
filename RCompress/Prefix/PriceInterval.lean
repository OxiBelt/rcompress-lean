import RCompress.Prefix.SlotDepth

namespace RCompress.PrefixCode.Bid
open Dual

variable {b f p q : Nat}

theorem stable (positive : 0 < b) (live : 0 < f) (lo : p ≤ q) (hi : q ≤ p+1) :
    Stable b q (2^b*f) (choose b p f) := by
  obtain ⟨small,cap⟩ := bounds positive p f
  refine ⟨small,cap,?_,?_⟩
  · by_cases done : choose b p f = b
    · exact Or.inl done
    · right
      have room : choose b p f < b := by omega
      have multiplier : q ≤ atLevel f (choose b p f+1) :=
        Nat.le_trans hi (next live room)
      exact Nat.le_trans (Nat.mul_le_mul_right _ multiplier)
        (Nat.le_of_eq (scale room _))
  · by_cases last : choose b p f = 1
    · exact Or.inl last
    · right
      have yes := (selected (b := b) (p := p) live (by omega : 2 ≤ choose b p f)).mp (Nat.le_refl _)
      exact Nat.le_trans (Nat.le_of_eq (scale cap f).symm)
        (Nat.mul_le_mul_right _ (Nat.le_trans yes.2 lo))

theorem certificate (positive : 0 < b) (live : 0 < f) (p : Nat)
    {d : Nat} (lo : 0 < d) (hi : d ≤ b) :
    tax b p (2^b*f) (choose b p f) ≤ tax b p (2^b*f) d :=
  minimum (stable positive live (Nat.le_refl _) (Nat.le_succ _)) lo hi

theorem tie (positive : 0 < b) (live : 0 < f) (p : Nat) :
    tax b (p+1) (2^b*f) (choose b p f) = tax b (p+1) (2^b*f) (choose b (p+1) f) := by
  obtain ⟨small,cap⟩ := bounds positive p f
  obtain ⟨l,h⟩ := bounds positive (p+1) f
  exact Nat.le_antisymm (minimum (stable positive live (Nat.le_succ _) (Nat.le_refl _)) l h)
    (certificate positive live _ small cap)

end RCompress.PrefixCode.Bid
