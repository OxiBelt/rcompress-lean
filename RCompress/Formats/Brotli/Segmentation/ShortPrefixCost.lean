import RCompress.Formats.Brotli.Segmentation.SafeTail

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def tiles (n : Nat) := (n+3)/4
def cost (n : Nat) := Lane.account (Lane.height n) n

theorem height_eq (n : Nat) : Lane.height (tiles n) = Lane.height n - 2 := by
  have e (k : Nat) : Lane.height (tiles n) ≤ k ↔ Lane.height n-2 ≤ k := by
    rw [height_iff,Nat.sub_le_iff_le_add,height_iff,Nat.pow_add]
    unfold tiles;omega
  exact Nat.le_antisymm ((e _).mpr (Nat.le_refl _)) ((e _).mp (Nat.le_refl _))

theorem exactCost (n : Nat) :
    (cost n).merges+ones (n-1) = n-1 ∧
    (cost n).digits = n-1 ∧ (cost n).stages = 2*Lane.height n-1 :=
  Lane.exactCost ((height_iff ..).mp (Nat.le_refl _))

theorem stages (n : Nat) :
    (cost (tiles n)).stages = (cost n).stages-4 := by
  rw [(exactCost _).2.2,(exactCost _).2.2,height_eq]
  omega

theorem comparisons {n : Nat} (lo : 5 ≤ n) :
    (cost (tiles n)).stages+4 = (cost n).stages := by
  have high : 2 < Lane.height n := by
    by_cases low : Lane.height n ≤ 2
    · have := (height_iff ..).mp low;omega
    omega
  rw [stages,(exactCost _).2.2];omega

theorem bounds {n : Nat} (hi : n ≤ 31) :
    tiles n ≤ 8 ∧ (cost (tiles n)).merges ≤ 4 ∧
    (cost (tiles n)).digits ≤ 7 ∧ (cost (tiles n)).stages ≤ 5 ∧
    (cost (tiles n)).merges ≤ (cost n).merges := by
  have all : ∀ i : Fin 32, let k := tiles i.val
      k ≤ 8 ∧ (cost k).merges ≤ 4 ∧ (cost k).digits ≤ 7 ∧ (cost k).stages ≤ 5 ∧
      (cost k).merges ≤ (cost i.val).merges := by decide +kernel
  exact all ⟨n,by omega⟩

theorem sharp :
    cost (tiles 31) = ⟨4,7,5⟩ ∧ cost 31 = ⟨26,30,9⟩ := by decide +kernel

end Tile

end RCompress.Brotli.Segment
