import RCompress.Algorithms.Reservation.OfflineProfile

namespace RCompress.LZ.Reservation

namespace Regret

variable {p : Budget} {c : Curve} {v g : Nat} {xs ys : List Nat}

theorem reduction (ref : Faithful p v c) :
    Valid (impose p c g) v xs ↔ Valid p v xs ∧ Within p v xs g := by
  rw [equivalent]
  apply and_congr_right
  intro _
  constructor
  · intro priced n pos le zs valid
    obtain ⟨best,low,eq⟩ := ref n le
    have earlier := priced n pos le
    rw [eq] at earlier
    exact Nat.le_trans earlier (Nat.add_le_add_right (low.2 zs valid) _)
  · intro all n pos le
    obtain ⟨zs,best,eq⟩ := ref n le
    rw [eq]
    exact all _ pos le _ best.1

theorem threshold (ref : Faithful p v c) :
    Valid (impose p c g) v xs ↔ Valid p v xs ∧ loss p v xs ≤ g := by
  rw [reduction ref]
  exact and_congr_right fun valid => (lossIff valid).symm

theorem chosen (ref : Faithful p v c) (x : Winner p v xs) :
    Best (impose p c (loss p v xs)) v xs := by
  refine ⟨(threshold ref).mpr ⟨x.1,Nat.le_refl _⟩,?_⟩
  intro zs ok
  have ⟨legal,bound⟩ := (threshold ref).mp ok
  exact (x.2 _ legal).2 bound

theorem oneWinner (x : Winner p v xs) (y : Winner p v ys) : xs = ys := by
  obtain ⟨c,ref⟩ := baselineExists ⟨xs,x.1⟩
  have eq := Nat.le_antisymm (x.2 _ y.1).1 (y.2 _ x.1).1
  have earlier := chosen ref x
  rw [eq] at earlier
  exact Reservation.unique earlier (chosen ref y)

end Regret

end RCompress.LZ.Reservation
