import RCompress.Formats.Container.TileEstimate

namespace RCompress.Container.Tiles.Density

def Ratio (low high den m n : Nat) :=
  low * count m * count n ≤ den * count (m+n) ∧
    den * count (m+n) ≤ high * count m * count n

instance (l h d m n : Nat) : Decidable (Ratio l h d m n) := by unfold Ratio;infer_instance

namespace Ratio

variable {l h d m n : Nat}

theorem flip (ok : Ratio l h d m n) : Ratio l h d n m := by
  unfold Ratio at *
  rw [Nat.mul_right_comm,Nat.mul_right_comm h,Nat.add_comm n m]
  exact ok

theorem advance (first : Ratio l h d m n) (last : Ratio l h d m (n+3)) :
    Ratio l h d m (n+4) := by
  unfold Ratio at *
  rw [recurrence,← Nat.add_assoc,recurrence,
    Nat.mul_add,Nat.mul_add,Nat.mul_add]
  rw [← Nat.add_assoc m n 3] at last
  simp only [Nat.mul_left_comm _ 2]
  omega

def Four (P : Nat → Prop) (i : Nat) := P i ∧ P (i+1) ∧ P (i+2) ∧ P (i+3)

instance (P : Nat → Prop) [DecidablePred P] (i : Nat) : Decidable (Four P i) := by
  unfold Four
  infer_instance

theorem extend {P : Nat → Prop} {i : Nat} (row : Four P i)
    (step : ∀ j, P j → P (j+3) → P (j+4)) {t : Nat} (ok : i ≤ t) : P t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ok
  clear ok
  induction k using words.induct with
  | case1 => exact row.1
  | case2 => exact row.2.1
  | case3 => exact row.2.2.1
  | case4 => exact row.2.2.2
  | case5 k large small =>
    exact step (i+k) small large

def Square (l h d i : Nat) := Four (fun m => Four (Ratio l h d m) i) i

instance (l h d i : Nat) : Decidable (Square l h d i) := by unfold Square;infer_instance

theorem propagate {i : Nat} (base : Square l h d i) (a : i ≤ m) (b : i ≤ n) :
    Ratio l h d m n := by
  have right (j : Nat) (r : Four (Ratio l h d j) i) := extend r (fun _ => advance) b
  have left : Four (Ratio l h d n) i :=
    ⟨flip (right _ base.1),flip (right _ base.2.1),
      flip (right _ base.2.2.1),flip (right _ base.2.2.2)⟩
  exact flip (extend left (fun _ => advance) a)

end Ratio
end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density.Ratio

theorem powers {l h d i n q : Nat} (grid : Square l h d i)
    (low : l ≤ 4*d) (high : d ≤ h) (large : i ≤ n) (pos : 0 < q) :
    l^q * (count n)^q ≤ 4*d^q * count (n*q) ∧
      d^q * count (n*q) ≤ h^q * (count n)^q := by
  induction q with
  | zero => contradiction
  | succ k ih =>
    by_cases first : k = 0
    · rw [first]
      simp only [Nat.zero_add,Nat.pow_one,Nat.mul_one]
      exact ⟨Nat.mul_le_mul_right _ low,Nat.mul_le_mul_right _ high⟩
    obtain ⟨a,b⟩ := ih (by omega)
    have size : i ≤ n*k := Nat.le_trans large (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨c,d'⟩ := propagate grid large size
    rw [Nat.mul_succ,Nat.add_comm (n*k) n,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    constructor
    · calc
        _ = (l*count n)*(l^k*(count n)^k) := by ac_rfl
        _ ≤ (l*count n)*(4*d^k*count (n*k)) := Nat.mul_le_mul_left _ a
        _ = 4*d^k*(l*count n*count (n*k)) := by ac_rfl
        _ ≤ 4*d^k*(d*count (n+n*k)) := Nat.mul_le_mul_left _ c
        _ = _ := by ac_rfl
    · calc
        _ = d^k*(d*count (n+n*k)) := by ac_rfl
        _ ≤ d^k*(h*count n*count (n*k)) := Nat.mul_le_mul_left _ d'
        _ = h*count n*(d^k*count (n*k)) := by ac_rfl
        _ ≤ h*count n*(h^k*(count n)^k) := Nat.mul_le_mul_left _ b
        _ = _ := by ac_rfl

end RCompress.Container.Tiles.Density.Ratio

namespace RCompress.Container.Tiles.Density.Ratio

def left := 3304834223263758484653254242564222280625460251571120729328802
def right := 3304834223263758484653254242564222280625460251571120729328803

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem square463 : Square left right (2^200) 463 := by
  decide +kernel

end RCompress.Container.Tiles.Density.Ratio
