import RCompress.Algorithms.Reservation.RecoverSchedule
import RCompress.Algorithms.Reservation.OracleMinimum

namespace RCompress.LZ.Reservation

namespace Plan

def solve (p : Budget) (v : Nat) : Option (List Nat) :=
  match build p v with
  | .ok s => some (events s.rows v).reverse
  | .error _ => none

theorem exactSolution (p : Budget) (v : Nat) : solve p v = oracle p v := by
  rw [solve]
  cases report : build p v with
  | error f =>
    obtain ⟨bad,le⟩ := failure report
    exact (noneIff.mpr (bad.2.2.1 v le)).symm
  | ok s =>
    obtain ⟨ok,size⟩ := success report
    exact (correct.mpr (reconstruction ok.valid (by omega : v < s.rows.size)).1).symm

theorem meetsGoal {p : Budget} {v : Nat} {xs : List Nat} :
    solve p v = some xs ↔ Valid p v xs ∧ ∀ ys, Valid p v ys → xs.sum ≤ ys.sum := by
  rw [exactSolution]
  exact correct

theorem rejected {p : Budget} {v : Nat} :
    solve p v = none ↔ ¬∃ xs, Valid p v xs := by
  rw [exactSolution,noneIff]

theorem limited {p : Budget} {v : Nat} {xs : List Nat} (hit : solve p v = some xs) :
    ∃ t, build p v = .ok t ∧ t.rows.size = v+1 ∧
      t.probes ≤ 2*v-1 ∧ events t.rows v = xs.reverse ∧ xs.length ≤ v := by
  have best : Best p v xs := meetsGoal.mp hit
  obtain ⟨s,ok⟩ := existsBuild.mpr ⟨xs,best.1⟩
  obtain ⟨good,len⟩ := success ok
  exact ⟨s,ok,len,(probeCount ok).2,recover good.valid (by omega) best,best.1.1.height⟩

end Plan

end RCompress.LZ.Reservation
