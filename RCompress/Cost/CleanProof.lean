import RCompress.Algorithms.Demand.CleanCells
import RCompress.Algorithms.Demand.Wheel

namespace RCompress.LZ.Demand

variable {p : Limits} {cap slots : Nat} {qs : List Query}

theorem clean (room : p.window+max 1 p.maxLength < slots)
    (used : ∀ q ∈ qs, Usable p cap q) : Safe slots cap qs := by
  have neq (i j : Nat) (ne : i ≠ j) (a : i < j+slots) (b : j < i+slots) :
      i%slots ≠ j%slots := by
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact (PhaseCache.distinct (by omega) lt (by omega)).symm
    · exact PhaseCache.distinct (by omega) lt (by omega)
  constructor
  · intro q mem i hi j hj diff
    have x := (used q mem).2.2 i hi
    have y := (used q mem).2.2 j hj
    exact neq i j diff (by omega) (by omega)
  · have any : qs.Pairwise (fun _ _ => True) := List.pairwise_of_forall (fun _ _ => trivial)
    apply any.imp_of_mem
    intro q r haveQ haveR _ same i hit
    obtain ⟨lo,high,_⟩ := used q haveQ
    have bound := (used r haveR).2.2 i hit
    exact neq _ _ (by omega) (by omega) (by omega)

theorem largeEnough (room : p.window+max 1 p.maxLength < slots) :
    Uniform p slots cap := by
  intro h ts x valid
  exact clean room (usable valid cap (fun _ m => Nat.le_of_eq (last_iff.mp m)))

end RCompress.LZ.Demand
