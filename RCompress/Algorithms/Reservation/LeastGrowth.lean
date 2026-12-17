import RCompress.Algorithms.Reservation.InverseOptimum

namespace RCompress.LZ.Reservation

namespace Inverse

variable {h p r d v y : Nat} {xs : List Nat}

/-- Every schedule reaching at least v needs as many events as the
    inverse path. The latter may still fail the write constraint. -/
theorem shortest (pos : 0 < d) (room : d ≤ factor h p d)
    (other : Valid (ratio h p r d pos) y xs) (le : v ≤ y) :
    (path h p d v).length ≤ xs.length := by
  induction xs generalizing v y with
  | nil =>
    have z : 0 = y := other.1.last
    rw [show v = 0 by omega,beginPath]
    exact Nat.le_refl _
  | cons x xs ih =>
    have eq : x = y := other.1.last
    subst x
    obtain ⟨prior,can⟩ := prior other
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact Nat.zero_le _
    have nonzero := Nat.lt_of_lt_of_le pos room
    have low := (inverse nonzero).mpr ((charges pos).mp can).2.1
    have less := Nat.le_trans (monotone nonzero le) low
    rw [splitPath pos room live,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (ih prior less)

theorem jointMinimum (pos : 0 < d) (room : d ≤ factor h p d)
    (ok : Valid (ratio h p r d pos) v (path h p d v)) :
    ∀ zs, Valid (ratio h p r d pos) v zs →
      (path h p d v).sum ≤ zs.sum ∧ (path h p d v).length ≤ zs.length :=
  fun zs valid => ⟨(optimal pos room ok).2 zs valid,shortest pos room valid (Nat.le_refl _)⟩

end Inverse

end RCompress.LZ.Reservation
