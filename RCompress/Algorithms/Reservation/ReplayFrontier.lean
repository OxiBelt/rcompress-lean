import RCompress.Algorithms.Reservation.ReconstructionLoads
import RCompress.Algorithms.Reservation.MarkEffort

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

namespace Wide

/-- Greatest nonnegative integer price per masked count at which
    the word procedure still strictly improves the specified model. -/
def threshold (baseline fixed counts : Nat) : Option Nat :=
  if fixed < baseline then some ((baseline-fixed-1)/counts) else none

theorem thresholdEq {scalar startup counts : Nat} (live : 0 < counts) (price : Nat) :
    startup + price * counts < scalar ↔
      ∃ cap, threshold scalar startup counts = some cap ∧ price ≤ cap := by
  rw [threshold]
  split
  next ok =>
    simp only [Option.some.injEq]
    rw [show (∃ cap, (scalar-startup-1)/counts = cap ∧ price ≤ cap) ↔
        price ≤ (scalar-startup-1)/counts from ⟨by rintro ⟨_,rfl,le⟩;exact le,fun le => ⟨_,rfl,le⟩⟩,
      Nat.le_div_iff_mul_le live]
    omega
  next no => simp [Nat.not_lt.mpr (by omega : scalar ≤ startup + price*counts)]

theorem positive {p : Budget} {m : Packed} {v : Nat} (ok : buildPacked p v = .ok m)
    (large : 0 < v) : 0 < (restore m).2.counts := by
  obtain ⟨xs,best,bill,_⟩ := successSpace ok
  obtain ⟨s,_,track,size⟩ := reference ok
  have eq := replayEq track size best
  obtain ⟨same,_,meter⟩ := restored ok
  rw [meter,same,eq,bill]
  dsimp only
  rw [List.reverse_reverse]
  have cost := best.1.1.cost
  cases xs with
  | nil => simp at cost;omega
  | cons y ys =>
    rw [corners,List.sum_cons]
    rw [List.sum_cons] at cost
    split <;> omega

theorem crossover {p : Budget} {m : Packed} {v : Nat} (ok : buildPacked p v = .ok m)
    (large : 0 < v) (setup readCost bitCost price : Nat) :
    let z := (restore m).2
    let fixed := setup+readCost*z.loads
    fixed + price*z.counts < bitCost*(replay m).2 ↔
      ∃ cap, threshold (bitCost*m.high) fixed z.counts = some cap ∧ price ≤ cap := by
  intro z fixed
  rw [(paid ok).2.1]
  exact thresholdEq (positive ok large) _

end Wide

end Marks

end RCompress.LZ.Reservation
