import RCompress.Formats.Brotli.Snapshots.Order.SupportPolicy

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

def Bill.Dominates (a b : Bill) := a.traffic ≤ b.traffic ∧ a.storage ≤ b.storage ∧
  (a.traffic < b.traffic ∨ a.storage < b.storage)

theorem spacePositive {len : Nat} (pos : 0 < len) :
    (plainCost len).storage < (rollingCost len).storage := by
  simp only [plainCost,rollingCost,initialGroups pos];omega

theorem noUniversal (len : Nat) : ¬ (rollingCost len).Dominates (plainCost len) := by
  intro h
  by_cases pos : 0 < len
  · exact Nat.not_le.mpr (spacePositive pos) h.2.1
  · have z : len = 0 := by omega
    subst len
    obtain ⟨_,_,gap⟩ := h
    change 0 < 0 ∨ 0 < 0 at gap
    omega

theorem both (len : Nat) :
    (plainCost len).Dominates (rollingCost len) ↔ 0 < len ∧ len < 18 := by
  constructor
  · intro low
    have h := mt (crossover len).mpr (Nat.not_lt.mpr low.1)
    by_cases z : len = 0
    · subst len
      have eq : rollingCost 0 = plainCost 0 := rfl
      rw [eq] at low
      have bad := low.2.2
      omega
    · omega
  · rintro ⟨pos,short⟩
    have le := Nat.le_of_not_gt (mt (crossover len).mp (Nat.not_le.mpr short))
    exact ⟨le,Nat.le_of_lt (spacePositive pos),Or.inr (spacePositive pos)⟩

theorem image (v : Policy) (cap : Nat) {base vs : List UInt64} (ok : Eligible base vs) :
    emit base vs (adaptive v cap base.length (Palette.ranks base vs)).best = output v base vs := by
  rw [preserves v cap (scope ok),agrees v ok,make,propose]
  simp [Palette.ranks]

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
