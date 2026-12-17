import RCompress.Algorithms.Reservation.ExactPlanner
import RCompress.Algorithms.Reservation.RegretSearch

namespace RCompress.LZ.Reservation

namespace Regret

def atThreshold (p : Budget) (c : Curve) (v : Nat) :=
  Plan.solve (impose p c (locate p c v).gap) v

def solve (p : Budget) (v : Nat) : Option (List Nat) :=
  match ok : Plan.build p v with
  | .ok _ => atThreshold p (profile ok) v
  | .error _ => none

variable {p : Budget} {v : Nat} {c : Curve} {xs : List Nat}

theorem chosenBest (ref : Faithful p v c)
    (best : Best (impose p c (locate p c v).gap) v xs) :
    Winner p v xs ∧ loss p v xs = (locate p c v).gap := by
  obtain ⟨valid,cap⟩ := (threshold ref).mp best.1
  have minimum (ys : List Nat) (ok : Valid p v ys) : (locate p c v).gap ≤ loss p v ys :=
    (tight ref).mpr ⟨ys,ok,(lossIff ok).mp (Nat.le_refl _)⟩
  refine ⟨⟨valid,?_⟩,Nat.le_antisymm cap (minimum _ valid)⟩
  intro ys feasible
  refine ⟨Nat.le_trans cap (minimum _ feasible),fun le => best.2 _ ?_⟩
  exact (threshold ref).mpr ⟨feasible,Nat.le_trans le cap⟩

theorem selected (ref : Faithful p v c) :
    ∃ xs, atThreshold p c v = some xs ∧ Winner p v xs ∧
      loss p v xs = (locate p c v).gap := by
  obtain ⟨xs,ok⟩ := possibleIff.mp (initialBound ref).1
  obtain ⟨ys,eq,best⟩ := attained ⟨xs,ok⟩
  exact ⟨ys,(Plan.exactSolution ..).trans eq,chosenBest ref best⟩

theorem result (possible : ∃ xs, Valid p v xs) :
    ∃ xs, solve p v = some xs ∧ Winner p v xs := by
  obtain ⟨s,ok⟩ := Plan.existsBuild.mpr possible
  obtain ⟨xs,eq,win,_⟩ := selected (faithful ok)
  refine ⟨xs,?_,win⟩
  rw [solve]
  split
  next other hit =>
    rw [ok] at hit
    cases hit
    exact eq
  next _ hit => rw [ok] at hit;contradiction

end Regret

end RCompress.LZ.Reservation
