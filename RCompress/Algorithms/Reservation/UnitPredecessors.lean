import RCompress.Algorithms.Reservation.GrowthLaw

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

def twice : Shape where
  high x := 2*(x+1)
  parent y := (y-1)/2
  grows := by intros;omega
  strict := by intros;omega
  adjoint := by intros;omega

variable {s : Shape} {x y : Nat}

theorem origin (s : Shape) : s.parent 0 = 0 :=
  Nat.eq_zero_of_le_zero ((s.adjoint 0 0).mpr (Nat.zero_le _))

theorem lifted (s : Shape) (y : Nat) : y ≤ s.high (s.parent y) :=
  (s.adjoint _ _).mp (Nat.le_refl _)

theorem smaller (s : Shape) (pos : 0 < y) : s.parent y < y := by
  have live := s.grows (y-1)
  have low := (s.adjoint (y-1) y).mpr (by omega)
  omega

theorem ordered (s : Shape) (le : x ≤ y) : s.parent x ≤ s.parent y :=
  (s.adjoint _ _).mpr (Nat.le_trans le (lifted s y))

theorem oneStep (s : Shape) (n : Nat) :
    s.parent n ≤ s.parent (n+1) ∧ s.parent (n+1) ≤ s.parent n+1 := by
  have le := lifted s n
  have inc := s.strict (Nat.lt_succ_self (s.parent n))
  exact ⟨ordered s (Nat.le_succ n),(s.adjoint _ _).mpr
    (Nat.lt_of_le_of_lt le inc)⟩

theorem upperParent (s : Shape) (n : Nat) : s.parent (s.high n) = n := by
  have le := (s.adjoint n _).mpr (Nat.le_refl _)
  have high := lifted s (s.high n)
  exact Nat.le_antisymm le (Nat.le_of_not_gt fun lt => Nat.not_le_of_gt (s.strict lt) high)

theorem nextParent (s : Shape) (n : Nat) : s.parent (s.high n+1) = n+1 := by
  have jump := (oneStep s (s.high n)).2
  rw [upperParent] at jump
  have lt : n < s.parent (s.high n+1) := Nat.lt_of_not_ge fun le =>
    Nat.not_succ_le_self _ ((s.adjoint _ _).mp le)
  exact Nat.le_antisymm jump lt

end Levels

end Regret

end RCompress.LZ.Reservation
