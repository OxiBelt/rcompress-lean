import RCompress.Formats.Brotli.Snapshots.Order.GatherTrade

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

theorem pageCap (len : Nat) {u : Nat} (pos : 0 < u) :
    Page.amount (8*u) len ≤ Page.amount 8 len := by
  have h := (Page.minimal (n := len) (by decide : 0 < 8)).mp
    (Nat.le_refl (Page.amount 8 len))
  exact (Page.minimal (by omega : 0 < 8*u)).mpr
    (Nat.le_trans h (Nat.mul_le_mul_right _ (by omega)))

variable (g : Gather) (v : Policy) (n : Nat) (xs : List Nat)

theorem scratch (k : Nat) :
    (audit g v n xs k).cost.peakEarly ≤ Page.amount 8 xs.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [grow]
    simp only [measure,recordCost]
    split
    · have le := pageCap xs.length (Nat.succ_pos k)
      exact Nat.max_le.mpr ⟨ih,le⟩
    · exact ih

theorem volume (k : Nat) (le : k ≤ Ranges.budget xs.length) :
    (audit g v n xs k).cost.early =
      ((upto k).map (readsAt xs.length)).sum + 2*taps xs.length (upto k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have active : live (k+1) xs.length := by unfold Ranges.budget at le;unfold live;omega
    have ext : upto (k+1) = upto k ++ [k+1] := by simp [upto,List.range_succ]
    have prev := ih (by omega)
    rw [grow]
    simp only [measure,recordCost,ite_eq_left active,Ledger.add,ext,taps,
      List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at prev ⊢
    omega

theorem full :
    let cost := (audit g v n xs (Ranges.budget xs.length)).cost
    cost.peakLate ≤ cost.peakEarly ∧ cost.peakEarly ≤ groups xs ∧
      cost.early = requests xs.length+2*taps xs.length (periods xs.length) ∧
      cost.late + 2*cost.waste = cost.early+cost.extra :=
  ⟨(measured ..).2.2,scratch ..,volume _ _ _ _ _ (Nat.le_refl _),(measured ..).2.1.symm⟩

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
