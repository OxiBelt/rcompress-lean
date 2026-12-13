import RCompress.Cost.FlatBound
import RCompress.Formats.Brotli.OptimalBook
import RCompress.Experiments.CollapsePeak

namespace RCompress.Brotli.Run.FlatCost
open PrefixCode Wire

/-- Cost above the two-bit minimum for an auxiliary field. -/
def penalty (d : Nat) := (putSmall d).length-2

def above (ds : List Nat) := (ds.map penalty).sum

variable {es ds : List Nat} {d i j s n : Nat}

theorem charge (es : List Nat) :
    (fields es).length = 2*es.length + above es ∧ Aux.area es ≤ 4*(fields es).length := by
  induction es with
  | nil => decide
  | cons d es ih =>
    have localCost : (putSmall d).length = 2 + penalty d := by unfold penalty;have := small_cost d;omega
    have use : Aux.slot d ≤ 4*(putSmall d).length := by
      rcases d with _|(_|(_|(_|(_|d))))
      all_goals try decide
      simp [Aux.slot,cost,putSmall]
    have h : above (d::es) = penalty d + above es := rfl
    rw [Aux.field_charge,Aux.area_cons,h,List.length_cons];omega

theorem one_fee (ds : List Nat) (i : Nat) : penalty (width ds i) ≤ above ds := by
  induction ds generalizing i with
  | nil => simp [width];exact Nat.le_refl 0
  | cons d ds ih =>
    have cost : above (d::ds) = penalty d + above ds := rfl
    rw [cost]
    cases i with
    | zero => exact Nat.le_add_right ..
    | succ i => exact Nat.le_trans (ih i) (Nat.le_add_left ..)

theorem two_fees (ds : List Nat) (unique : i ≠ j) :
    penalty (width ds i) + penalty (width ds j) ≤ above ds := by
  induction ds generalizing i j with
  | nil => simp [width];exact Nat.le_refl 0
  | cons d ds ih =>
    have bill : above (d::ds) = penalty d + above ds := rfl
    rw [bill]
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j => exact Nat.add_le_add_left (one_fee ds j) _
    | succ i =>
      cases j with
      | zero =>
        rw [Nat.add_comm]
        exact Nat.add_le_add_left (one_fee ds i) _
      | succ j => exact Nat.le_trans (ih (i := i) (j := j) (by omega)) (Nat.le_add_left ..)

theorem sent (fit : s+es.length ≤ 18) :
    above (placeLengths (List.replicate s 0 ++ es)) = above es := by
  have perm := Aux.rearrange (ds := List.replicate s 0 ++ es) (by simpa using fit)
  rw [above,(perm.map penalty).sum_nat]
  simp [above,show penalty 0 = 0 by rfl]

theorem letter (positive : 0 < d) (used : 0 < n) : n+2 ≤ penalty d + d*n := by
  rcases d with _|(_|(_|d))
  · contradiction
  · simp [penalty,putSmall,Nat.add_comm]
  · rw [show penalty 2 = 1 by rfl];omega
  · have more := Nat.mul_le_mul_right n (show 3 ≤ d+3 by omega)
    change n+2 ≤ penalty (d+3) + (d+3)*n
    omega

end RCompress.Brotli.Run.FlatCost
