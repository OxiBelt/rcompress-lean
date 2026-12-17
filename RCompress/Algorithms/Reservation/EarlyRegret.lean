import RCompress.Algorithms.Reservation.ClipPaths

namespace RCompress.LZ.Reservation

namespace Regret

/-- Compare actual writes at every positive stop against each valid
    competitor built specifically for that shorter horizon. -/
def Within (p : Budget) (v : Nat) (xs : List Nat) (g : Nat) :=
  ∀ n, 0 < n → n ≤ v → ∀ ys, Valid p n ys → (atDemand n xs).writes ≤ ys.sum+g

variable {p : Budget} {n v g : Nat} {xs ys : List Nat}

theorem charge (order : Steps v xs) (pos : 0 < n) (le : n ≤ v) :
    (atDemand n xs).writes = (clip n xs).sum + ((atDemand n xs).held-n) := by
  induction order with
  | zero => omega
  | @more x y zs prior lt ih =>
    rw [atDemand,clip,prior.last]
    split
    next low => exact ih low
    next =>
      simp only [List.sum_cons]
      omega

theorem paid (ok : Valid p v xs) (pos : 0 < n) (le : n ≤ v)
    (best : Best p n ys) :
    ys.sum + ((atDemand n xs).held-n) ≤ (atDemand n xs).writes := by
  rw [charge ok.1 pos le]
  exact Nat.add_le_add_right (best.2 _ (cut ok le).1) _

theorem slack (ok : Valid p v xs) (fee : Within p v xs g)
    (pos : 0 < n) (le : n ≤ v) : (atDemand n xs).held ≤ n+g := by
  have cmp := fee n pos le _ (cut ok le).1
  rw [charge ok.1 pos le] at cmp
  omega

theorem monotone {k : Nat} (ok : Within p v xs g) (le : g ≤ k) :
    Within p v xs k :=
  fun i pos hi _ valid => Nat.le_trans (ok i pos hi _ valid) (Nat.add_le_add_left le _)

end Regret

end RCompress.LZ.Reservation
