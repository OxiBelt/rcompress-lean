import RCompress.Algorithms.Reservation.EarliestExtension

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

/-- Successive maximum capacities are strictly increasing. The
    backward threshold inverts the same edge constraint. -/
structure Shape where
  high : Nat → Nat
  parent : Nat → Nat
  grows : ∀ x, x < high x
  strict : ∀ {x y}, x < y → high x < high y
  adjoint : ∀ x y, parent y ≤ x ↔ y ≤ high x

/-- No terminal or minimax solution is assumed here. The bounds
    test local edges at an already optimal prefix. -/
structure Applies (p : Budget) (s : Shape) : Prop where
  bound : ∀ {x y paid}, Can p x paid y → y ≤ s.high x
  reaches : ∀ {x xs}, Best p x xs → Can p x xs.sum (s.high x)

def constantIncrease (n : Nat) : Shape where
  high x := x+n+1
  parent y := y-(n+1)
  grows := by intros;omega
  strict := by intros;omega
  adjoint := by intros;omega

variable {p : Budget} {s : Shape} {x y : Nat} {xs : List Nat}

theorem exactReach (ok : Applies p s) (best : Best p x xs) :
    reach p x xs.sum = s.high x := by
  have live := (affordable.mp (ok.reaches best)).2
  have allowed : Can p x xs.sum (reach p x xs.sum) :=
    affordable.mpr ⟨Nat.lt_of_lt_of_le (s.grows x) live,Nat.le_refl _⟩
  exact Nat.le_antisymm (ok.bound allowed) live

theorem enough (ok : Applies p s) (best : Best p x xs) (lt : x < y) :
    Can p x xs.sum y ↔ s.parent y ≤ x := by
  rw [affordable,exactReach ok best,and_iff_right lt,s.adjoint]

end Levels

end Regret

end RCompress.LZ.Reservation
