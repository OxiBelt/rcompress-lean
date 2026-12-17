import RCompress.Algorithms.Reservation.TrafficThreshold
import RCompress.Algorithms.Reservation.ResizeLimit

namespace RCompress.LZ.Reservation

namespace Joint

def fromRate (h p d v : Nat) : Option (List Nat × Nat) :=
  if d = 0 then none else
  (threshold h p d).map (fun r => (schedule h p d v,r))

theorem result {h p d v r : Nat} {xs : List Nat} (pos : 0 < d)
    (ok : fromRate h p d v = some (xs,r)) :
    Valid (ratio h p r d pos) v xs ∧ xs.length ≤ depth (speed h p d) d v ∧
    Uniform h p r d pos ∧ ∀ j, j < r → ¬Uniform h p j d pos := by
  rw [fromRate,ite_eq_right (by omega : ¬d = 0)] at ok
  obtain ⟨s,got,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨all,least⟩ := tightGrid pos got
  have fit := necessary pos all
  exact ⟨achievable pos fit _,Nat.le_trans (eventBound pos fit _) (Nat.min_le_right ..),all,least⟩

theorem absent (h p d v : Nat) (pos : 0 < d) :
    fromRate h p d v = none ↔ ¬∃ r, Uniform h p r d pos := by
  rw [fromRate,ite_eq_right (by omega : ¬d = 0),Option.map_eq_none_iff,unbounded pos]

end Joint

end RCompress.LZ.Reservation
