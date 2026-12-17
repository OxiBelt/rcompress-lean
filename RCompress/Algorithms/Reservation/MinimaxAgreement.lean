import RCompress.Algorithms.Reservation.MinimaxPlan

namespace RCompress.LZ.Reservation

namespace Regret

variable {p : Budget} {v : Nat} {xs : List Nat}

theorem impossible (no : ¬∃ xs, Valid p v xs) : solve p v = none := by
  rw [solve]
  split
  next s hit => exact False.elim (no (Plan.existsBuild.mp ⟨s,hit⟩))
  next => rfl

theorem equality (p : Budget) (v : Nat) : solve p v = exhaustive p v := by
  by_cases yes : ∃ xs, Valid p v xs
  · obtain ⟨xs,hx,wx⟩ := result yes
    obtain ⟨ys,hy,wy⟩ := attainedWinner yes
    rw [hx,hy,oneWinner wx wy]
  · rw [impossible yes,absent.mpr yes]

theorem winner : solve p v = some xs ↔ Winner p v xs := by
  constructor
  · intro found
    by_cases feasible : ∃ ys, Valid p v ys
    · obtain ⟨zs,eq,win⟩ := result feasible
      rw [found] at eq
      cases eq
      exact win
    · rw [impossible feasible] at found
      contradiction
  · intro win
    obtain ⟨zs,eq,other⟩ := result ⟨xs,win.1⟩
    rwa [oneWinner win other]

theorem negative : solve p v = none ↔ ¬∃ xs, Valid p v xs := by
  rw [equality,absent]

end Regret

end RCompress.LZ.Reservation
