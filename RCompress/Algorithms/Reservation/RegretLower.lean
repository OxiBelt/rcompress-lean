import RCompress.Algorithms.Reservation.CostIncrements
import RCompress.Algorithms.Reservation.RegretObjective

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

variable {s : Shape} {p : Budget} {v g : Nat} {xs : List Nat}

theorem atLast (ok : Applies p s) (valid : Valid p v (v::xs))
    (stop : Within p v (v::xs) g) :
    v ≤ g + depth s (top xs+1) := by
  obtain ⟨earlier,edge⟩ := prior valid
  have cmp := stop (top xs+1) (Nat.succ_pos _) edge.1 _ (best ok (top xs+1)).1
  rw [issued earlier.1 (Nat.lt_succ_self _)] at cmp
  have low := (best ok _).2 _ earlier
  have rise := increment s (top xs)
  dsimp only [fee] at cmp low rise
  omega

theorem necessary (ok : Applies p s) (valid : Valid p v xs) (stop : Within p v xs g) :
    v ≤ g + depth s v := by
  cases xs with
  | nil =>
    have eq : 0 = v := valid.1.last
    omega
  | cons y ys =>
    have eq : y = v := valid.1.last
    subst y
    have low := atLast ok valid stop
    have bound := depthMono s (show top ys+1 ≤ v from (prior valid).2.1)
    omega

theorem lower (ok : Applies p s) (valid : Valid p v xs) :
    v - depth s v ≤ loss p v xs := by
  have := necessary ok valid ((lossIff valid).mp (Nat.le_refl _))
  omega

end Levels

end Regret

end RCompress.LZ.Reservation
