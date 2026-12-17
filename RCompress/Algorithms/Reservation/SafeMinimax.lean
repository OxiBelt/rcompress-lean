import RCompress.Algorithms.Reservation.InverseLevels
import RCompress.Algorithms.Reservation.OnlineGrowth

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

/-- Ascending growth needs only the current ceiling and the next
    memory limit. No prefix costs or table are evaluated. -/
def grow (s : Shape) (v x : Nat) (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | k+1 =>
    if v ≤ x then xs
    else
      let y := s.high x
      if v ≤ y then v::xs else grow s v y (y::xs) k

def emit (s : Shape) (v : Nat) := grow s v 0 [] v

theorem edgePolicy (s : Shape) (k : Nat) :
    chain s (edge s k) = policy s (edge s k) := by
  cases k with
  | zero => simp [policy,edge,chainZero]
  | succ k =>
    have pos := levelLower s (k+1)
    rw [policy,ite_eq_right (by omega),depthAt,Nat.add_sub_cancel,edgeStep]

theorem growEq {s : Shape} {v k fuel : Nat} (low : edge s k ≤ v)
    (room : v ≤ edge s k + fuel) :
    grow s v (edge s k) (chain s (edge s k)) fuel = policy s v := by
  induction fuel generalizing k with
  | zero =>
    rw [grow,show v = edge s k by omega,edgePolicy]
  | succ n ih =>
    rw [grow]
    split
    next done => rw [show v = edge s k by omega,edgePolicy]
    next later =>
      dsimp only
      split
      next final =>
        have hi : v ≤ edge s (k+1) := final
        have level := lastLayer (by omega : edge s k < v) hi
        rw [policy,ite_eq_right (by omega),level,Nat.add_sub_cancel]
      next more =>
        have step : edge s k < edge s (k+1) := s.grows _
        have le : edge s (k+1) ≤ v := Nat.le_of_not_ge more
        have next := ih le (by omega)
        rwa [edgeStep] at next

theorem emits (s : Shape) (v : Nat) : emit s v = policy s v := by
  have eq := growEq (s := s) (k := 0) (v := v) (fuel := v)
    (by rw [edge];omega) (by rw [edge];omega)
  rwa [edge,chainZero] at eq

theorem direct {h b d r : Nat} (pos : 0 < d) (safe : Inverse.Safe h b r d) (v : Nat) :
    let p := ratio h b r d pos
    let xs := emit (rational h b d pos (Nat.le_of_lt safe.1)) v
    Robust p v xs (v-(Inverse.path h b d v).length) ∧
    xs.length = (Inverse.path h b d v).length ∧
    Regret.solve p v = some xs ∧ greedy p v = some xs := by
  dsimp only
  rw [emits,← chainEq pos (Nat.le_of_lt safe.1)]
  have ok := attachment pos safe
  exact ⟨certificate ok v,policyDepth _ _,(optimal ok v).1,greedyEq ok v⟩

end Levels

end Regret

end RCompress.LZ.Reservation
