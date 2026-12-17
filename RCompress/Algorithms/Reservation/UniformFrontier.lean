import RCompress.Algorithms.Reservation.TightMemory
import RCompress.Algorithms.Reservation.UniformSchedule

namespace RCompress.LZ.Reservation

namespace Joint

theorem frontier (h p r d : Nat) (pos : 0 < d) :
    Uniform h p r d pos ↔ Feasible h p r d :=
  ⟨necessary pos,sufficient pos⟩

theorem exactCurve (h p r d : Nat) (pos : 0 < d) :
    let a := min (2*d) (min h (p-d))
    (∀ v, ∃ xs, Valid (ratio h p r d pos) v xs) ↔
      d < a ∧ a*a ≤ r*(a-d) :=
  frontier h p r d pos

theorem strictMemory {h p r d : Nat} {pos : 0 < d} (live : Uniform h p r d pos) :
    d < h ∧ 2*d < p ∧ 4*d ≤ r := by
  have valid := necessary pos live
  obtain ⟨_,_,_,_,_⟩ := rates valid
  have floor := (certificate r d pos).mp (fun v => ⟨_,charged h p r d pos,live v⟩)
  omega

theorem baseCase (h p d : Nat) (pos : 0 < d) :
    Uniform h p (4*d) d pos ↔ 2*d ≤ h ∧ 3*d ≤ p := by
  constructor
  · intro live
    obtain ⟨above,cap,held,peak,traffic⟩ := rates (necessary pos live)
    obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le cap
    have slope := Nat.sub_add_cancel (Nat.le_of_lt above)
    have eqn : speed h p d * speed h p d = 4*d*(speed h p d-d) + e*e := by grind
    have squared : e*e = 0 := by omega
    have zero : e = 0 := by simpa [Nat.mul_eq_zero] using squared
    omega
  · rintro ⟨held,peak⟩
    exact (exactFactor pos held peak).mpr (Nat.le_refl _)

end Joint

end RCompress.LZ.Reservation
