import RCompress.Algorithms.Reservation.ScanAccounting
import RCompress.Algorithms.Reservation.UnitSchedules

namespace RCompress.LZ.Reservation

namespace Plan

/-- For every target, unit growth attains the success upper bound. -/
theorem sharp (v : Nat) : ∃ s, build (fixed 1 2 (v+1)) v = .ok s ∧
    s.probes = 2*v-1 ∧ s.rows.size = v+1 ∧ 2*(row s.rows v).spent = v*(v+1) := by
  obtain ⟨s,hit⟩ := existsBuild.mpr ((exactSpace v (v+1)).mpr (by omega))
  obtain ⟨ok,len⟩ := success hit
  obtain ⟨xs,best,cell⟩ := ok.valid v (by omega)
  have eq := forced best.1 (by intro i;rw [fixedCap];simp)
  subst xs
  refine ⟨s,hit,?_,len,?_⟩
  · rw [(probeCount hit).1,cell]
    cases v with
    | zero => rfl
    | succ n =>
      change n+1 + top (tight n) = _
      rw [(stepsTight n).last]
      omega
  · rw [cell]
    exact triangular v

/-- On a horizon that is exactly one past the last feasible row,
    every allowed probe can also be spent on a negative query. -/
theorem sharpFailure (r : Nat) (pos : 0 < r) :
    ∃ f, build (fixed 1 2 r) (2*r) = .error f ∧ f.atSize = 2*r ∧ f.probes = 4*r-1 := by
  cases hit : build (fixed 1 2 r) (2*r) with
  | ok t =>
    have := (exactSpace (2*r) r).mp (existsBuild.mp ⟨_,hit⟩)
    omega
  | error f =>
    obtain ⟨fail,le⟩ := failure hit
    have low : 2*r ≤ f.atSize := by
      apply Nat.le_of_not_gt
      intro small
      have feasible := (exactSpace f.atSize r).mpr (by omega)
      exact fail.2.2.1 _ (Nat.le_refl _) feasible
    have := fail.2.2.2
    exact ⟨f,rfl,Nat.le_antisymm le low,by omega⟩

end Plan

end RCompress.LZ.Reservation
