import RCompress.Algorithms.Reservation.OracleMinimum

namespace RCompress.LZ.Reservation

def farthest (p : Budget) (v : Nat) : Nat → List Nat → Option (List Nat)
  | 0,xs => if top xs = v then some xs else none
  | fuel+1,xs =>
    if top xs = v then some xs else
      let y := min v (reach p (top xs) xs.sum)
      if top xs < y then farthest p v fuel (y::xs) else none

def greedy (p : Budget) (v : Nat) := farthest p v v []

variable {p : Budget} {v x fuel : Nat} {xs ys : List Nat}

theorem legal (base : Valid p x xs) (hit : farthest p v fuel xs = some ys) :
    Valid p v ys := by
  induction fuel generalizing x xs with
  | zero =>
    rw [farthest] at hit
    split at hit
    next goal =>
      cases hit
      rwa [← goal,base.1.last]
    next => contradiction
  | succ k ih =>
    rw [farthest] at hit
    split at hit
    next goal =>
      cases hit
      rwa [← goal,base.1.last]
    next =>
      dsimp only at hit
      split at hit
      next progress =>
        rw [base.1.last] at progress hit
        exact ih (more base (affordable.mpr ⟨progress,Nat.min_le_right ..⟩)) hit
      next => contradiction

theorem greedyValid (hit : greedy p v = some ys) : Valid p v ys := legal (start p) hit

theorem lower (hit : greedy p v = some ys) :
    ∃ plan, oracle p v = some plan ∧ plan.sum ≤ ys.sum := by
  have ok := greedyValid hit
  obtain ⟨zs,found,best⟩ := attained ⟨_,ok⟩
  exact ⟨_,found,best.2 _ ok⟩

end RCompress.LZ.Reservation
