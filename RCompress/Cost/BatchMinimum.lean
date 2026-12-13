import RCompress.Cost.HazardLower
import RCompress.Algorithms.Demand.GroupRun

namespace RCompress.LZ.Demand

def Snapshot (p : Limits) (slots cap : Nat) :=
  ∀ (h : Bytes) (ts : List Token) (x : Bytes), Expands p h ts x →
    ∀ q ∈ (solve cap h.length ts (last (h.length+x.length))).plan, Separate slots cap q

theorem snapshot_iff {W L slots cap : Nat} (length : 3 ≤ L)
    (count : 0 < slots) : Snapshot ⟨W,3,L⟩ slots cap ↔ W < slots := by
  constructor
  · intro safe
    apply Nat.lt_of_not_ge
    intro low
    have e := Hazard.realize (prop := fun jobs => ∀ q ∈ jobs, Separate slots cap q)
      (W := W) (L := L) (cap := cap) safe count low (Nat.le_refl 3) length
    exact Hazard.distinct e count (Nat.mod_self _)
  · intro hi h ts x valid q hit i a j b ne
    have used := usable valid cap (roots := last (h.length+x.length))
      (fun _ e => Nat.le_of_eq (last_iff.mp e)) q hit
    have ir : q.base-W ≤ i ∧ i ≤ q.base := used.2.2 i a
    have jr : q.base-W ≤ j ∧ j ≤ q.base := used.2.2 j b
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact (PhaseCache.distinct count lt (by omega)).symm
    · exact PhaseCache.distinct count lt (by omega)

theorem standard_snapshot (cap slots : Nat) (positive : 0 < slots) :
    Snapshot ⟨32768,3,258⟩ slots cap ↔ 32769 ≤ slots :=
  snapshot_iff (by decide) positive

end RCompress.LZ.Demand
