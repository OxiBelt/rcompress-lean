import RCompress.Algorithms.Reservation.RepeatedGain
import RCompress.Algorithms.Reservation.RegretObjective

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

variable {p : Budget} {s : Shape} {x y g : Nat}

theorem boundGain (ok : Applies p s) (x : Nat) : gain s x ≤ x+1 :=
  Nat.le_trans (limits s x).2 (best ok _).1.1.height

theorem append (ok : Applies p s)
    (earlier : Within p x (chain s x) g) (paid : y ≤ gain s x+g) :
    Within p y (y::chain s x) g := by
  intro n pos le zs valid
  rw [atDemand,(best ok x).1.1.last]
  split
  next low => exact earlier _ pos low zs valid
  next high =>
    have price := increasing (best ok (x+1)) valid (by omega)
    have eq := identity s x
    unfold fee at eq
    dsimp only
    omega

/-- A terminal optimum is cheap enough at every earlier demand to
    finance any last edge at the latter's exact onset excess. -/
theorem prefixCost (ok : Applies p s) (x : Nat) :
    Within p x (chain s x) (x+1-gain s x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with z|live
    · subst x;intro n pos hi;omega
    have lt := smaller s live
    have prior := ih _ lt
    have price := parentGain s x
    rw [chainStep s live]
    exact append ok (Regret.monotone prior (by omega)) (by omega)

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
