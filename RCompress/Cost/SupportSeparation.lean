import RCompress.Experiments.ScaledBooks

namespace RCompress.Deflate.Surplus
open PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

def cost (k : Nat) (merged : Bool) (b : Books) :=
  weight (freq k merged) (width b.literals) (support merged)

theorem best {k : Nat} (pos : 0 < k) (merged : Bool) (b : Books)
    (has : Required b.literals (support merged)) :
    cost k merged (books merged) ≤ cost k merged b := by
  rw [cost,achieves]
  exact against pos b.left has

theorem difference (k : Nat) :
    cost k false (books false) = cost k true (books true) + 2*k := by
  rw [cost,cost,achieves,achieves,gain]

theorem unbounded (cap : Nat) :
    ∃ k, 0 < k ∧ ∀ b : Books, Required b.literals (support false) →
      cost k true (books true) + 5 + cap < cost k false b := by
  refine ⟨cap+3,by omega,?_⟩
  intro b live
  have le := best (by omega : 0 < cap+3) false b live
  rw [difference] at le
  omega

end RCompress.Deflate.Surplus
