import RCompress.Algorithms.Reservation.ExtendRecord
import RCompress.Algorithms.Reservation.MinimaxCharacterization

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

variable {s : Shape} {p : Budget} {v k : Nat} {xs : List Nat}

theorem minimumParent (ok : Applies p s) (level : depth s v = k+1)
    (valid : Valid p v (v::xs)) (fee : Within p v (v::xs) (v-(k+1))) :
    edge s k ≤ top xs := by
  have low := atLast ok valid fee
  have pos := (layer s level).1
  have upper := levelLower s k
  apply Nat.le_of_not_gt
  intro smaller
  have bound := (depthIff s (top xs+1) k).mpr smaller
  omega

theorem maximal (ok : Applies p s) (level : depth s v = k+1) :
    Robust p v (v::chain s (edge s k)) (v-(k+1)) := by
  obtain ⟨low,high⟩ := layer s level
  obtain ⟨valid,attains⟩ := appendEdge ok low high (prefixPolicy ok k)
  refine ⟨valid,attains,?_⟩
  intro other g possible paid
  have bound := necessary ok possible paid
  refine ⟨by omega,?_⟩
  intro cap
  cases other with
  | nil =>
    have z : 0 = v := possible.1.last
    omega
  | cons y ys =>
    have same : y = v := possible.1.last
    subst y
    have threshold := minimumParent ok level possible (Regret.monotone paid cap)
    have prev := increasing (best ok _) (prior possible).1 threshold
    rw [List.sum_cons,List.sum_cons]
    omega

end Levels

end Regret

end RCompress.LZ.Reservation
