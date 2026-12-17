import RCompress.Algorithms.Reservation.BudgetWitness

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

def solveLimit (s : Shape) (v g : Nat) : Option (List Nat) :=
  if v = 0 then some [] else
    if target v g < depth s v then some (candidate s v (target v g)) else none

variable {p : Budget} {s : Shape} {c : Curve} {xs ys : List Nat} {v g : Nat}

theorem baseline (ref : Faithful p v c) : Cheapest p v g xs ↔ Best (impose p c g) v xs := by
  rw [Cheapest,Best,reduction ref]
  constructor
  · rintro ⟨valid,fit,least⟩
    refine ⟨⟨valid,fit⟩,?_⟩
    intro zs ok
    obtain ⟨yes,low⟩ := (reduction ref).mp ok
    exact least zs yes low
  · rintro ⟨⟨valid,fit⟩,least⟩
    exact ⟨valid,fit,fun _ yes low => least _ ((reduction ref).mpr ⟨yes,low⟩)⟩

theorem unique (a : Cheapest p v g xs) (b : Cheapest p v g ys) : xs = ys := by
  obtain ⟨_,ref⟩ := baselineExists ⟨_,a.1⟩
  exact Reservation.unique ((baseline ref).mp a) ((baseline ref).mp b)

theorem zero (p : Budget) (g : Nat) : Cheapest p 0 g [] :=
  ⟨Reservation.start p,by intro n pos hi;omega,fun _ _ _ => Nat.zero_le _⟩

theorem correctLimit (ok : Applies p s) : solveLimit s v g = some xs ↔ Cheapest p v g xs := by
  rw [solveLimit]
  split
  next z =>
    subst v
    exact ⟨fun eq => (Option.some.inj eq) ▸ zero p g,fun h => congrArg some (unique (zero p g) h)⟩
  next live =>
    split
    next hi =>
      have optimal := cheaper ok hi
      exact ⟨fun eq => (Option.some.inj eq) ▸ optimal,
        fun h => congrArg some (unique optimal h)⟩
    next short =>
      constructor
      · intro eq;contradiction
      · intro h
        have bound := necessary ok h.1 h.2.1
        exact False.elim (short ((feasibleCut s (by omega : 0 < v)).mpr (by omega)))

theorem refusal (s : Shape) (v g : Nat) :
    solveLimit s v g = none ↔ g < v-depth s v := by
  by_cases z : v = 0
  · simp [solveLimit,z]
  · simp only [solveLimit,ite_eq_right z,feasibleCut s (by omega : 0 < v)]
    split <;> simp_all <;> omega

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
