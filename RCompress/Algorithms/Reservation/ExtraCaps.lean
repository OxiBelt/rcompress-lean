import RCompress.Algorithms.Reservation.OnlineLimits

namespace RCompress.LZ.Reservation

namespace Regret

/-- An increasing benchmark bill at each demand, independent of
    the chosen reservation policy. -/
structure Curve where
  amount : Nat → Nat
  mono : ∀ {i j}, i ≤ j → amount i ≤ amount j

def impose (p : Budget) (c : Curve) (g : Nat) : Budget where
  cap n := ⟨(p.cap n).held,(p.cap n).peak,min (p.cap n).writes (c.amount n+g)⟩
  monotone := by
    intro i j le
    have old := p.monotone le
    have new := c.mono le
    exact ⟨old.1,old.2.1,by dsimp only;have := old.2.2;omega⟩

variable {p : Budget} {c : Curve} {g h v : Nat} {xs : List Nat}

theorem equivalent : Valid (impose p c g) v xs ↔
    Valid p v xs ∧ ∀ n, 0 < n → n ≤ v → (atDemand n xs).writes ≤ c.amount n + g := by
  simp only [Valid,Bill.within,impose,Nat.le_min]
  grind

theorem relax (ok : Valid (impose p c g) v xs) (le : g ≤ h) :
    Valid (impose p c h) v xs := by
  obtain ⟨old,fees⟩ := equivalent.mp ok
  exact equivalent.mpr ⟨old,fun n pos bound =>
    Nat.le_trans (fees _ pos bound) (Nat.add_le_add_left le _)⟩

theorem terminal (ok : Valid (impose p c g) v xs) : xs.sum ≤ c.amount v+g := by
  rcases Nat.eq_zero_or_pos v with z|pos
  · have h := ok.1.height
    rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)];exact Nat.zero_le _
  · have high := (equivalent.mp ok).2 v pos (Nat.le_refl _)
    rwa [(endpoint ok.1).2] at high

end Regret

end RCompress.LZ.Reservation
