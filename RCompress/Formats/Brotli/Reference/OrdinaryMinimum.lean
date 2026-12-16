import RCompress.Formats.Brotli.Reference.OrdinaryChoice

namespace RCompress.Brotli.Singleton
open Wire Encode

def ordinaryPrice (d : Nat) := fee false (ordinary d).1 (ordinary d).2

theorem meetBudget {d k : Nat} (lo : 0 < d) (min : 6 ≤ k) (fit : d ≤ regular k) :
    ordinaryPrice d ≤ k := by
  by_cases big : 34 ≤ k
  · exact Nat.le_trans (standard d lo (Nat.le_trans fit (regularCap _))).2 big
  rw [regular,ite_eq_right (by omega),ite_eq_left (by omega : k < 34)] at fit
  rw [ordinaryPrice,ordinary]
  split
  next small =>
    change fee false start (recent d) ≤ k
    rw [(initial lo small).2]
    exact min
  split
  next mid =>
    have low : 8 ≤ k := by split at fit <;> omega
    exact Nat.le_trans (direct lo mid).2 low
  next far =>
    have enough : 9 ≤ k := by
      split at fit
      · omega
      · split at fit <;> omega
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at fit
    have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show k-4 ≤ 29 by omega)
    rw [ite_eq_left (show d ≤ 536870992 by omega)]
    have room : d ≤ reach (params false long) (k-9) := by
      rw [longReach,show k-9+5 = k-4 by omega]
      exact fit
    have last : (params false long).afterDirect+2*(k-9)*(params false long).scale ≤
        (params false long).cutoff 63 := by
      change 128+2*(k-9)*8 ≤ 512
      omega
    have fee := (eligible lo room last).2
    rw [show field false long = 9 by rfl,show 9+(k-9) = k by omega] at fee
    exact fee

theorem optimal {c : ConfigId} {i : Index} {d : Nat} (alt : legal false c i d) :
    ordinaryPrice d ≤ fee false c i :=
  meetBudget alt.2.2.2 (regularLow alt).1 (regularLow alt).2.1

theorem threshold {k d : Nat} (low : 0 < d) :
    (∃ c i, legal false c i d ∧ fee false c i ≤ k) ↔ 6 ≤ k ∧ d ≤ regular k := by
  constructor
  · rintro ⟨c,i,ok,h⟩
    obtain ⟨bound,cap,lim⟩ := regularLow ok
    refine ⟨by omega,?_⟩
    by_cases hi : 34 ≤ k
    · simpa [regular,show ¬k < 6 by omega,show ¬k < 8 by omega,
        show ¬k = 8 by omega,show ¬k < 34 by omega] using lim
    have growth := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_right h 4)
    unfold regular at cap ⊢
    repeat' first | omega | split at cap | split
    all_goals exact Nat.le_trans (show d ≤ 80 by omega) (Nat.le_add_left ..)
  · rintro ⟨min,le⟩
    exact ⟨_,_,(standard _ low (Nat.le_trans le (regularCap _))).1,meetBudget low min le⟩

end RCompress.Brotli.Singleton
