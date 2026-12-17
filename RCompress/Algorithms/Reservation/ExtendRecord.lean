import RCompress.Algorithms.Reservation.RecordIncrement
import RCompress.Algorithms.Reservation.RegretLower

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

variable {s : Shape} {p : Budget} {v k : Nat}

theorem appendEdge (ok : Applies p s) (low : edge s k < v) (high : v ≤ edge s (k+1))
    (earlier : Within p (edge s k) (chain s (edge s k)) (edge s k-k)) :
    Valid p v (v::chain s (edge s k)) ∧
    Within p v (v::chain s (edge s k)) (v-(k+1)) := by
  have old := best ok (edge s k)
  refine ⟨more old.1 (truncate (ok.reaches old) high low),?_⟩
  intro n pos le xs valid
  rw [atDemand,old.1.1.last]
  split
  next early =>
    have paid := earlier n pos early _ valid
    omega
  next late =>
    have base := increasing (best ok (edge s k+1)) valid (by omega)
    have jump := record s k
    unfold fee at jump
    dsimp only
    omega

theorem prefixPolicy (ok : Applies p s) (k : Nat) :
    Within p (edge s k) (chain s (edge s k)) (edge s k-k) := by
  induction k with
  | zero => intro n pos le;rw [edge] at le;omega
  | succ k ih =>
    rw [edgeStep]
    exact (appendEdge ok (s.grows (edge s k)) (Nat.le_refl _) ih).2

end Levels

end Regret

end RCompress.LZ.Reservation
