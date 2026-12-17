import RCompress.Algorithms.Reservation.PriceConstraints

namespace RCompress.LZ.Reservation

/-- Highest capacity affordable at the *next* replacement, if any.
    A nonincreasing result permits no extension. -/
def reach (p : Budget) (x cost : Nat) :=
  let cap := p.cap (x+1)
  min cap.held (min (cap.peak-x) (cap.writes-cost))

variable {p : Budget} {x y z cost paid : Nat}

theorem affordable :
    Can p x cost y ↔ x < y ∧ y ≤ reach p x cost := by
  simp only [Can,Bill.within,reach]
  omega

theorem cheaper (le : paid ≤ cost) : reach p x cost ≤ reach p x paid := by
  simp only [reach]
  omega

theorem monotone (ok : Can p x cost y) (le : paid ≤ cost) : Can p x paid y := by
  rw [affordable] at ok ⊢
  exact ⟨ok.1,Nat.le_trans ok.2 (cheaper le)⟩

theorem truncate (ok : Can p x cost y) (hi : z ≤ y) (lo : x < z) : Can p x cost z :=
  affordable.mpr ⟨lo,Nat.le_trans hi (affordable.mp ok).2⟩

theorem finalBill {xs : List Nat} (ok : Valid p x xs) (pos : 0 < x) :
    xs.sum ≤ (p.cap x).writes := by
  have h := (ok.2 x pos (Nat.le_refl _)).2.2
  rwa [(endpoint ok.1).2] at h

end RCompress.LZ.Reservation
