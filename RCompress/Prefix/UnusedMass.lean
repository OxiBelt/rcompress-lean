import RCompress.Prefix.Histogram
import RCompress.Prefix.Saturation

namespace RCompress.PrefixCode.PM

variable {ws ls : List Nat} {i b : Nat}

theorem remove_head {x : Nat} (live : 0 < x) (cap : x ≤ b) :
    used ls b < used (x::ls) b := by
  rw [contribution,ite_eq_left ⟨live,cap⟩]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem suffix_fit {x : Nat} (ok : Fits (x::ls) b) : Fits ls b :=
  Fits_sublist ok (List.tail_sublist (x::ls))

theorem monotone (b : Nat) {xs ys : List Nat} (sub : xs.Sublist ys) :
    used xs b ≤ used ys b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [used,used]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (sub.count_le _)

theorem release (ok : Fits ls b) (cov : Covers ws ls)
    (skip : width ws i = 0) (pos : 0 < width ls i) :
    used (compress ws ls) b < used ls b := by
  induction ws generalizing ls i with
  | nil =>
    have h : used [] b = 0 := by clear ok;induction b <;> simp [used, *]
    have m := List.count_pos_iff.mpr (List.mem_of_getElem? (width_spec pos).1)
    have le := (width_spec pos).depth_le ok
    have low : 0 < used ls (width ls i) := Nat.lt_of_lt_of_le m (count_le _ pos)
    have := scaled ls le
    rw [compress,h]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos low (Nat.two_pow_pos _)) this
  | cons a ws ih =>
    cases ls with
    | nil => simp [width] at pos
    | cons d ls =>
      have tail : Covers ws ls := cov.later
      have cap := ok.2 _ List.mem_cons_self
      cases i with
      | zero =>
        have zero : a = 0 := skip
        subst a
        rw [compress]
        exact Nat.lt_of_le_of_lt (monotone b (projection tail).1) (remove_head pos cap)
      | succ i =>
        have less := ih (i := i) (suffix_fit ok) tail (by simpa [width] using skip)
          (by simpa [width] using pos)
        cases a with
        | zero =>
          rw [compress,contribution]
          exact Nat.lt_of_lt_of_le less (Nat.le_add_right ..)
        | succ a =>
          simp only [compress,List.headD_cons,List.tail_cons,contribution]
          exact Nat.add_lt_add_right less _

end RCompress.PrefixCode.PM
