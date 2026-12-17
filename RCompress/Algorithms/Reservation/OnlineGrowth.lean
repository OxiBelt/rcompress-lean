import RCompress.Algorithms.Reservation.ExactMaximum
import RCompress.Algorithms.Reservation.LargestStep

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

variable {p : Budget} {s : Shape} {k v fuel : Nat}

theorem lastLayer (lo : edge s k < v) (hi : v ≤ edge s (k+1)) :
    depth s v = k+1 := by
  have up := (depthIff s v _).mpr hi
  have down : ¬depth s v ≤ k := by rw [depthIff];omega
  omega

theorem fromBoundary (ok : Applies p s) (le : edge s k ≤ v) (calls : v ≤ edge s k+fuel) :
    farthest p v fuel (chain s (edge s k)) = some (policy s v) := by
  induction fuel generalizing k with
  | zero =>
    have eq : v = edge s k := by omega
    subst v
    rw [farthest,(best ok _).1.1.last,ite_eq_left rfl]
    cases k with
    | zero => simp [edge,policy,chainZero]
    | succ k =>
      have pos := levelLower s (k+1)
      rw [policy,ite_eq_right (by omega),depthAt,Nat.add_sub_cancel,edgeStep]
  | succ f ih =>
    have prev := best ok (edge s k)
    rw [farthest,prev.1.1.last]
    split
    next done =>
      have base : chain s (edge s k) = policy s (edge s k) := by
        cases k with
        | zero => simp [policy,edge,chainZero]
        | succ k =>
          have pos := levelLower s (k+1)
          rw [policy,ite_eq_right (by omega),depthAt,Nat.add_sub_cancel,edgeStep]
      rw [← done,base]
    next more =>
      rw [exactReach ok prev]
      have up : edge s k < edge s (k+1) := s.grows _
      have go : edge s k < min v (s.high (edge s k)) :=
        Nat.lt_min.mpr ⟨by omega,s.grows _⟩
      dsimp only
      rw [ite_eq_left go]
      by_cases last : v ≤ edge s (k+1)
      · rw [Nat.min_eq_left (show v ≤ s.high (edge s k) from last)]
        have layer := lastLayer (by omega : edge s k < v) last
        cases f <;> rw [farthest,show top (v::chain s (edge s k)) = v by rfl,ite_eq_left rfl,
          policy,ite_eq_right (by omega),layer,Nat.add_sub_cancel]
      · rw [Nat.min_eq_right (show s.high (edge s k) ≤ v by exact Nat.le_of_not_ge last)]
        have step := ih (k := k+1) (by omega) (by omega)
        rwa [edgeStep] at step

theorem greedyEq (ok : Applies p s) (v : Nat) : greedy p v = some (policy s v) := by
  have run := fromBoundary (k := 0) (v := v) (fuel := v) ok
    (by rw [edge];omega) (by rw [edge];omega)
  rwa [edge,chainZero] at run

theorem same (ok : Applies p s) (v : Nat) : greedy p v = Regret.solve p v :=
  (greedyEq ok v).trans (optimal ok v).1.symm

end Levels

end Regret

end RCompress.LZ.Reservation
