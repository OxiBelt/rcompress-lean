import RCompress.Algorithms.Reservation.ExtensionLimit
import RCompress.Algorithms.Reservation.ScaledPotential

namespace RCompress.LZ.Reservation

namespace Joint

/-- The fuel bounds calls. Execution returns at the first reservation
    covering the requested ceiling, clipping only the last allocation. -/
def grow (a d v : Nat) : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | k+1,x,xs =>
    if v ≤ x then xs else
      let y := target a d x
      if v ≤ y then v::xs else grow a d v k y (y::xs)

def schedule (h p d v : Nat) := grow (speed h p d) d v v 0 []

variable {h p d r x v fuel : Nat} {xs : List Nat}

theorem growth (pos : 0 < d) (valid : Feasible h p r d)
    (old : Valid (ratio h p r d pos) x xs)
    (inv : Stable (speed h p d) d x xs.sum)
    (small : x ≤ v) (enough : v ≤ x+fuel) :
    Valid (ratio h p r d pos) v (grow (speed h p d) d v fuel x xs) := by
  induction fuel generalizing x xs with
  | zero =>
    have eq : x = v := by omega
    subst v
    exact old
  | succ n ih =>
    rw [grow]
    split
    next done =>
      obtain rfl := Nat.le_antisymm small done
      exact old
    next notYet =>
      have allowed := canGrow pos valid inv
      dsimp only
      split
      next last => exact more old (truncate allowed last (by omega))
      next moreNeeded =>
        have high := allowed.1
        exact ih (more old allowed)
          (by rw [List.sum_cons,Nat.add_comm];exact preserve pos (rates valid).1 inv)
          (by omega) (by omega)

theorem achievable (pos : 0 < d) (valid : Feasible h p r d) (v : Nat) :
    Valid (ratio h p r d pos) v (schedule h p d v) :=
  growth pos valid (start _) (by simp [Stable]) (Nat.zero_le _) (by omega)

theorem sufficient (pos : 0 < d) (valid : Feasible h p r d) :
    Uniform h p r d pos :=
  fun v => ⟨_,achievable pos valid v⟩

end Joint

end RCompress.LZ.Reservation
