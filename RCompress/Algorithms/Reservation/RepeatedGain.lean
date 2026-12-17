import RCompress.Algorithms.Reservation.PriceJump

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

theorem hit (s : Shape) (x : Nat) : gain s (s.high x) = gain s x+1 := by
  have a := identity s (s.high x)
  rw [stepAll s (s.high x+1),stepAll s (s.high x),upperParent,nextParent] at a
  have b := identity s x
  omega

theorem miss (s : Shape) {x : Nat} (ne : x ≠ s.high (s.parent x)) : gain s x = 1 := by
  have hi := lifted s x
  have upper := (s.adjoint (s.parent x) (x+1)).mpr (by omega)
  have eq := Nat.le_antisymm upper (oneStep s x).1
  have bill := identity s x
  rw [stepAll s (x+1),stepAll s x,eq] at bill
  omega

theorem gainIff (s : Shape) (x k : Nat) :
    k+2 ≤ gain s x ↔ ∃ y, x = s.high y ∧ k+1 ≤ gain s y := by
  constructor
  · intro large
    by_cases found : x = s.high (s.parent x)
    · refine ⟨s.parent x,found,?_⟩
      have eq := hit s (s.parent x)
      rw [← found] at eq
      omega
    have := miss s found
    omega
  · rintro ⟨y,rfl,prior⟩
    rw [hit]
    omega

theorem parentGain (s : Shape) (x : Nat) : gain s x ≤ gain s (s.parent x)+1 := by
  by_cases eq : x = s.high (s.parent x)
  · have value := hit s (s.parent x)
    rw [← eq] at value
    omega
  rw [miss s eq]
  omega

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
