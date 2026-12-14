import RCompress.Cost.TradeInterval

namespace RCompress.Brotli.Retention
open Resize

def Admitted (p : Budget) (i d cap j k : Nat) :=
  10 ≤ j ∧ j ≤ cap ∧ k ≤ d ∧ p.Fits (size i) d (size j) k

def Minimal (p : Budget) (i d cap j k : Nat) :=
  Admitted p i d cap j k ∧
    ∀ u v, Admitted p i d cap u v → u ≤ j → v ≤ k → u = j ∧ v = k

variable {p : Budget} {i j u d k v cap : Nat}

theorem Within.first (yes : Within p (size i) d cap j) : 10 ≤ j :=
  Nat.le_trans (Nat.le_max_left ..) yes.1

theorem Admitted.first (yes : Admitted p i d cap j k) : beginAt p ≤ j :=
  (le_size yes.1).mp yes.2.2.2.1

theorem Within.valid (h : p.Valid (size i) d) (lo : 10 ≤ i)
    (yes : Within p (size i) d cap j) :
    Admitted p i d cap j (keep p (size i) d j) := by
  have high := Nat.le_trans yes.2 (Nat.min_le_right ..)
  have low : p.window ≤ size j := (le_size yes.first).mpr yes.1
  refine ⟨yes.first,Nat.le_trans yes.2 (Nat.min_le_left ..),?_⟩
  rw [keep]
  split
  next on =>
    rw [pinned_floor h on] at low
    apply (feasible h on).mpr
    refine ⟨low,?_,rfl⟩
    rw [endAt,ite_eq_left on] at high
    dsimp only at high
    split at high
    · exact .inr (by assumption)
    · exact .inl (size_le.mpr high)
  next off =>
    rw [endAt,ite_eq_right off] at high
    exact down h low ((compare lo).mpr (Nat.le_trans high (first_before h lo)))

theorem bestAt (h : p.Valid (size i) d) (also : Admitted p i d cap j k) :
    keep p (size i) d j ≤ k := by
  by_cases on : p.movable = true
  · have other := (feasible h on).mp also.2.2
    rw [keep,ite_eq_left on,other.2.2]
    exact Nat.le_refl _
  · rw [keep,ite_eq_right on]
    exact fixed_lower (Bool.eq_false_iff.mpr on) also.2.2.2

theorem capacity (h : p.Valid (size i) d) (lo : 10 ≤ i) (x : Admitted p i d cap j k) :
    ∃ u, Within p (size i) d cap u ∧ u ≤ j ∧ keep p (size i) d u ≤ k := by
  let last := endAt p (size i) d
  by_cases paid : j ≤ last
  · have inRange : Within p (size i) d cap j := ⟨x.first,Nat.le_min.mpr ⟨x.2.1,paid⟩⟩
    exact ⟨j,inRange,Nat.le_refl _,bestAt h x⟩
  have smaller := Nat.le_of_lt (Nat.gt_of_not_le paid)
  have lastAllowed : Within p (size i) d cap last :=
    ⟨interval h lo,Nat.le_min.mpr ⟨Nat.le_trans smaller x.2.1,Nat.le_refl _⟩⟩
  refine ⟨last,lastAllowed,smaller,?_⟩
  rw [keep]
  split
  next on =>
    have ⟨_,allowed,amount⟩ := (feasible h on).mp x.2.2
    have eq : last = exponent (size i+p.credit d) := by
      unfold last endAt
      rw [ite_eq_left on]
      dsimp only
      split
      · rfl
      next no =>
        have lt := size_le.mp (allowed.resolve_right no)
        have : j ≤ last := by simp [last,endAt,on,no,lt]
        contradiction
    have reaches : size i + p.credit d ≤ size last := eq.symm ▸ rounded _
    omega
  next off => exact fixed_lower (Bool.eq_false_iff.mpr off) x.2.2.2

end RCompress.Brotli.Retention
