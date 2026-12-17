import RCompress.Algorithms.Reservation.InverseObstruction
import RCompress.Algorithms.Reservation.SafeInversion

namespace RCompress.LZ.Reservation

namespace Inverse

def Every (h p r d : Nat) (pos : 0 < d) :=
  ∀ v, Valid (ratio h p r d pos) v (path h p d v)

theorem characterization (h p r d : Nat) (pos : 0 < d) :
    Every h p r d pos ↔ Safe h p r d := by
  constructor
  · intro all
    rcases Nat.le_total (factor h p d) (2*d) with small|large
    · exact (throughTwo pos small).mpr (fun v => ⟨_,all v⟩)
    · exact ⟨by omega,Nat.le_of_not_gt (fun short =>
        defeats pos large short (all _))⟩
  · exact always pos

theorem alwaysBest (h p r d : Nat) (pos : 0 < d) :
    (∀ v, oracle (ratio h p r d pos) v = some (path h p d v)) ↔
    (d < min h (p-d) ∧ min h (p-d)*min h (p-d) ≤ r*(min h (p-d)-d)) := by
  refine ⟨fun all => (characterization h p r d pos).mp
    (fun v => (correct.mp (all v)).1),fun ok v => (exact pos ok v).1⟩

theorem permissive {h p d : Nat} (pos : 0 < d) (high : 2*d < factor h p d) :
    Joint.Uniform h p (4*d) d pos ∧ ¬ Every h p (4*d) d pos := by
  have upper := high
  unfold factor at upper
  refine ⟨(Joint.baseCase _ _ _ _).mpr (by omega),?_⟩
  rw [characterization]
  intro safe
  obtain ⟨_,ok⟩ := safe
  let a := factor h p d
  have less : 2*d < a := high
  have nonzero := Nat.sub_pos_of_lt less
  have positive := Nat.mul_pos nonzero nonzero
  have pair := Nat.sub_add_cancel (Nat.le_of_lt less)
  have sum := Nat.sub_add_cancel (show d ≤ a by omega)
  have eq : a*a = 4*d*(a-d) + (a-2*d)*(a-2*d) := by grind
  change a*a ≤ 4*d*(a-d) at ok
  omega

end Inverse

end RCompress.LZ.Reservation
