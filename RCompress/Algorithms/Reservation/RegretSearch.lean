import RCompress.Algorithms.Reservation.RegretUpper
import RCompress.Algorithms.Reservation.ThresholdBudget
import RCompress.Algorithms.Reservation.RegretOracle

namespace RCompress.LZ.Reservation

namespace Regret

def locate (p : Budget) (c : Curve) (v : Nat) : Report :=
  bisect (query p c v) 0 (v-1) (height v)

variable {p : Budget} {c : Curve} {v g : Nat}

theorem initialBound (ref : Faithful p v c) :
    First (possible p c v) (locate p c v).gap := by
  have good := upper ref
  exact found (f := query p c v) (rising p c v) (by simpa only [possible,Nat.zero_add] using good)
    (by intros;omega) (enough v)

theorem tight (ref : Faithful p v c) :
    (locate p c v).gap ≤ g ↔ ∃ xs, Valid p v xs ∧ Within p v xs g := by
  obtain ⟨hit,small⟩ := initialBound ref
  rw [← decision ref]
  exact ⟨fun le => rising p c v le hit,
    fun ok => Nat.le_of_not_gt (fun lt => small _ lt ok)⟩

theorem searchBudget (p : Budget) (c : Curve) (v : Nat) :
    let r := locate p c v
    r.calls ≤ height v ∧ r.probes ≤ r.calls*(2*v-1) :=
  meter (probeBound p c v) 0 _ _

theorem leastEq (ref : Faithful p v c) :
    (locate p c v).gap = least p v := by
  obtain ⟨_,best,_⟩ := ref v (Nat.le_refl _)
  obtain ⟨⟨xs,ok,eq⟩,min⟩ := leastLoss ⟨_,best.1⟩
  apply Nat.le_antisymm
  · exact (tight ref).mpr ⟨_,ok,(lossIff ok).mp (Nat.le_of_eq eq)⟩
  · obtain ⟨ys,legal,lossBound⟩ := (tight ref).mp (Nat.le_refl _)
    exact Nat.le_trans (min _ legal) ((lossIff legal).mpr lossBound)

end Regret

end RCompress.LZ.Reservation
