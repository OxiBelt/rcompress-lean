import RCompress.Cost.PinTraffic

namespace RCompress.PhaseCache

variable {p a b n : Nat}

theorem gain (pos : 0 < p) (less : a < b) (useful : b ≤ need p n) :
    benefit p a n < benefit p b n := by
  unfold need at useful
  unfold benefit
  by_cases first : n-p < p
  · rw [Nat.div_eq_of_lt first,Nat.mod_eq_of_lt first,Nat.zero_mul,Nat.zero_mul]
    omega
  · rw [Nat.min_eq_left (by omega : a ≤ p),Nat.min_eq_left (by omega : b ≤ p)]
    have h := Nat.mul_lt_mul_of_pos_left less (Nat.div_pos (by omega : p ≤ n-p) pos)
    omega

/-- Every feasible price is weakly dominated by a pin count in this range. -/
theorem cover {c : Trace} (pos : 0 < p) (n : Nat) (ok : Legal p a c) :
    ∃ k ≤ need p n, k ≤ a ∧ Legal p k (pin k) ∧ hits c p 0 n ≤ hits (pin k) p 0 n := by
  refine ⟨reserve p a n,Nat.min_le_right ..,Nat.min_le_left ..,
    legalPin (by unfold reserve need;omega),(best pos a n).2.2 c ok⟩

/-- Strict capacity or hit improvement is impossible at these points.
    This comparison allows a different, offline policy at every point. -/
theorem frontier (pos : 0 < p) (useful : b ≤ need p n) {c : Trace}
    (ok : Legal p a c) (cheap : a ≤ b) (good : hits (pin b) p 0 n ≤ hits c p 0 n) :
    a = b ∧ hits c p 0 n = hits (pin b) p 0 n := by
  have top := ok.upper pos n
  have cap : b ≤ p := by unfold need at useful;omega
  have exact := pinExact cap pos n
  have eq : a = b := by
    by_cases ne : a = b
    · exact ne
    have := gain pos (by omega : a < b) useful
    omega
  subst a
  omega

theorem flat (pos : 0 < p) (many : need p n ≤ a) :
    benefit p a n = n - min p n := by
  rw [← economical pos a n,reserve,Nat.min_eq_right many]
  unfold benefit need
  by_cases small : n-p < p
  · rw [Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_mul]
    omega
  · rw [Nat.min_eq_left (by omega : p ≤ n-p),Nat.min_self,Nat.mul_comm]
    have := Nat.mod_lt (n-p) pos
    have := Nat.mod_add_div (n-p) p
    omega

end RCompress.PhaseCache
