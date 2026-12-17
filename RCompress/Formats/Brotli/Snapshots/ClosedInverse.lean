import RCompress.Formats.Brotli.Snapshots.StablePeaks
import RCompress.Formats.Brotli.Snapshots.PathWitness
import RCompress.Formats.Brotli.Snapshots.WorstRejection

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

theorem decodeLine {q : State} (ok : Valid q) {n : Nat} (long : 4 ≤ n) :
    peak .decoder n q + q.1 + q.2 + 2 = 2*n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases early : k+1 = 4
    · have base : ∀ i : Fin 12, let p := state i.val
          peak .decoder 4 p + p.1 + p.2 + 2 = 8 := by decide +kernel
      have v := base ⟨slot q,(fits ok).1⟩
      rw [early]
      simpa only [(fits ok).2] using v
    have mature : 4 ≤ k := by omega
    rw [one mature q ok]
    have := ih mature
    omega

theorem rootLine (n : Nat) : peak .decoder n (0,0) = 2*(n-1) := by
  by_cases h : n < 4
  · have small : ∀ i : Fin 4, peak .decoder i.val (0,0) = 2*(i.val-1) := by decide +kernel
    exact small ⟨n,h⟩
  have d := decodeLine (q := (0,0)) ⟨by decide,by decide⟩ (Nat.le_of_not_gt h)
  dsimp only at d
  omega

theorem exactCeiling {n : Nat} {t : Table} (ok : Sound t n) :
    (∀ i, (traverse t n (0,0) i).2 ≤ 2*(n-1)) ∧
    (∃ i, i < mass n (0,0) ∧ (traverse t n (0,0) i).2 = 2*(n-1)) := by
  rw [←rootLine]
  have v : Valid (0,0) := ⟨by decide,by decide⟩
  exact ⟨allInputs t n v,recovered ok v⟩

theorem lowerStart :
    peak .decoder 4 (3,0) ≠ peak .decoder 3 (3,0) + 2 ∧
    peak .encoder 8 (1,2) ≠ peak .encoder 5 (1,2) + 5 := by decide +kernel

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
