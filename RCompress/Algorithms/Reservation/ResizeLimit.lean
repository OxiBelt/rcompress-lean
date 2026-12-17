import RCompress.Algorithms.Reservation.LayerCount

namespace RCompress.LZ.Reservation

namespace Joint

def depth (a d v : Nat) := interval a d * (v.log2+1)+1

theorem boundLength (a d k fuel x v : Nat) (xs : List Nat) (cover : v ≤ iterate a d k x) :
    (grow a d v fuel x xs).length ≤ xs.length + k := by
  induction k generalizing x xs fuel with
  | zero =>
    change v ≤ x at cover
    cases fuel <;> simp [grow,cover]
  | succ k ih =>
    cases fuel with
    | zero => simp [grow]
    | succ i =>
      rw [grow]
      by_cases done : v ≤ x
      · simp [done]
      · rw [ite_eq_right done]
        have prev := ih i (target a d x) (target a d x::xs) cover
        rw [List.length_cons] at prev
        dsimp only
        split
        · rw [List.length_cons];omega
        · omega

theorem cover {d a : Nat} (pos : 0 < d) (above : d < a) (v : Nat) :
    v ≤ iterate a d (depth a d v) 0 := by
  rw [depth,iterate]
  have gt := (lower pos above 0).1
  have high := Nat.mul_le_mul_left (2^(v.log2+1)) (show 1 ≤ target a d 0 from gt)
  rw [Nat.mul_one] at high
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.le_trans high (exponential pos above _ _))

theorem eventBound {d h p r : Nat} (pos : 0 < d) (ok : Feasible h p r d) (v : Nat) :
    (schedule h p d v).length ≤ min v (depth (speed h p d) d v) := by
  have size := (achievable pos ok v).1.height
  have lg := boundLength _ _ _ v 0 v [] (cover pos (rates ok).1 v)
  exact Nat.le_min.mpr ⟨size,by simpa [schedule] using lg⟩

end Joint

end RCompress.LZ.Reservation
