import RCompress.Algorithms.Reservation.PrefixControl
import RCompress.Algorithms.Reservation.ThresholdParent

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

variable {p : Budget} {s : Shape} {v x g k : Nat} {xs : List Nat}

theorem required (ok : Applies p s) (valid : Valid p v (v::xs)) (paid : Within p v (v::xs) g) :
    v ≤ gain s (top xs)+g := by
  obtain ⟨prev,can⟩ := prior valid
  have cmp := paid (top xs+1) (Nat.succ_pos _) can.1 _ (best ok (top xs+1)).1
  rw [issued prev.1 (Nat.lt_succ_self _)] at cmp
  have low := (best ok _).2 _ prev
  have jump := identity s (top xs)
  unfold fee at jump
  dsimp only at cmp
  omega

theorem edgeLoss (ok : Applies p s) (lt : x < v) (live : s.parent v ≤ x) :
    Valid p v (v::chain s x) ∧ loss p v (v::chain s x) = v - gain s x := by
  have prev := best ok x
  have valid := more prev.1 ((enough ok prev lt).mpr live)
  have prefixBudget := Regret.monotone (prefixCost ok x)
    (by omega : x+1-gain s x ≤ v-gain s x)
  refine ⟨valid,Nat.le_antisymm ((lossIff valid).mpr (append ok prefixBudget (by omega))) ?_⟩
  have compare := required ok valid ((lossIff valid).mp (Nat.le_refl _))
  rw [prev.1.1.last] at compare
  omega

theorem score (ok : Applies p s) (live : k < depth s v) :
    loss p v (candidate s v k) + gain s (pivot s v k) = v := by
  obtain ⟨low,lt,_⟩ := bounds s live
  have exactFee := (edgeLoss ok lt low).2
  have upper := boundGain ok (pivot s v k)
  rw [candidate,exactFee]
  omega

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
