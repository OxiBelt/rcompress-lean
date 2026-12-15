import Std

namespace RCompress.PrefixCode.Bid

/-- A closed interval with span n contains n+1 possible answers. -/
def search (g : Nat → Bool) (lo n : Nat) : Nat × Nat :=
  if n = 0 then (lo,0) else
    let m := n/2
    let found := if g (lo+m) then search g lo m else search g (lo+m+1) (n-m-1)
    (found.1,found.2+1)
termination_by n
decreasing_by all_goals omega

structure Cut (g : Nat → Bool) (lo n : Nat) (r : Nat × Nat) : Prop where
  lower : lo ≤ r.1
  upper : r.1 ≤ lo+n
  hit : g r.1 = true
  before : r.1 = 0 ∨ g (r.1-1) = false
  probes : 2^r.2 ≤ max 1 (2*n)

theorem shrink {n m k : Nat} (pos : 0 < n) (half : 2*m ≤ n) (paid : 2^k ≤ max 1 (2*m)) :
    2^(k+1) ≤ max 1 (2*n) := by rw [Nat.pow_succ];omega

theorem cut (g : Nat → Bool) (lo n : Nat) (openAt : lo = 0 ∨ g (lo-1) = false)
    (closed : g (lo+n) = true) : Cut g lo n (search g lo n) := by
  rw [search]
  split
  next done =>
    subst n
    exact ⟨Nat.le_refl _,Nat.le_refl _,closed,openAt,by simp⟩
  next active =>
    dsimp only
    split
    next yes =>
      have a := cut g lo (n/2) openAt yes
      exact ⟨a.lower,Nat.le_trans a.upper (by omega),a.hit,a.before,shrink (by omega) (by omega) a.probes⟩
    next no =>
      have start : g (lo+n/2+1-1) = false := Bool.eq_false_iff.mpr no
      have stop : g (lo+n/2+1+(n-n/2-1)) = true := by
        rw [show lo+n/2+1+(n-n/2-1) = lo+n by omega];exact closed
      have a := cut g (lo+n/2+1) (n-n/2-1) (Or.inr start) stop
      exact ⟨Nat.le_trans (by omega) a.lower,Nat.le_trans a.upper (by omega),a.hit,
        a.before,shrink (by omega) (by omega) a.probes⟩
termination_by n
decreasing_by all_goals omega

end RCompress.PrefixCode.Bid
