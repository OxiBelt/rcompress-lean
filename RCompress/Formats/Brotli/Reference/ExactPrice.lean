import RCompress.Formats.Brotli.Reference.JointOptimum

namespace RCompress.Brotli.Singleton
open Wire Encode

def fits (d k : Nat) : Prop :=
  if d ≤ ordinaryMax then 7 ≤ k ∧ d ≤ regular (k-1)
  else 22 ≤ k ∧ d ≤ extended (k-14)

theorem exactCost {k d : Nat} (lo : 0 < d) (hi : d ≤ wideMax) :
    (choose d).price ≤ k ↔ fits d k := by
  rw [charge,fits]
  split
  next small =>
    have witness := (standard d lo small).1
    have floor : 6 ≤ ordinaryPrice d := (regularLow witness).1
    constructor
    · intro h
      have fit : ∃ c i, legal false c i d ∧ fee false c i ≤ k-1 :=
        ⟨_,_,witness,show ordinaryPrice d ≤ k-1 by omega⟩
      exact ⟨by omega,((threshold lo).mp fit).2⟩
    · rintro ⟨fee,reach⟩
      have low := meetBudget (k := k-1) lo (by omega) reach
      omega
  next big =>
    have price : 8 ≤ widePrice d ∧ d ≤ extended (widePrice d) :=
      wideLow (largeCode lo hi).1
    constructor
    · intro h
      have enough := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show widePrice d-5 ≤ k-14-5 by omega)
      unfold extended at price ⊢
      omega
    · rintro ⟨_,reach⟩
      have lt : 240 < d := Nat.lt_of_le_of_lt (by decide : 240 ≤ ordinaryMax) (by omega)
      have low := largeFits lt hi reach
      omega

theorem monotonePrice {d e : Nat} (low : 0 < d) (le : d ≤ e) (hi : e ≤ wideMax) :
    (choose d).price ≤ (choose e).price := by
  have dFit := Nat.le_trans le hi
  have eLow := Nat.lt_of_lt_of_le low le
  by_cases small : e ≤ ordinaryMax
  · have fit := (exactCost eLow hi).mp (Nat.le_refl _)
    apply (exactCost low dFit).mpr
    rw [fits,ite_eq_left small] at fit
    rw [fits,ite_eq_left (Nat.le_trans le small)]
    omega
  · have fast : 8 ≤ widePrice e ∧ e ≤ extended (widePrice e) := wideLow (largeCode eLow hi).1
    rw [charge,charge,ite_eq_right small]
    by_cases dsmall : d ≤ ordinaryMax
    · have reach : d ≤ extended (widePrice e) := Nat.le_trans le fast.2
      have price := meetBudget low (by omega) (fitsRegular dsmall fast.1 reach)
      rw [ite_eq_left dsmall]
      omega
    · have beyond : 240 < d := Nat.lt_of_le_of_lt (by decide : 240 ≤ ordinaryMax) (by omega)
      rw [ite_eq_right dsmall]
      exact Nat.add_le_add_left (largeFits beyond dFit (Nat.le_trans le fast.2)) _

end RCompress.Brotli.Singleton
