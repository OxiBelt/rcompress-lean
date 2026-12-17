import RCompress.Algorithms.Reservation.ExtraCaps
import RCompress.Algorithms.Reservation.RegretObjective
import RCompress.Algorithms.Reservation.PricePointers
import RCompress.Algorithms.Reservation.ScanAccounting

namespace RCompress.LZ.Reservation

namespace Regret

/-- The curve agrees with all attainable offline optimum prices
    through v. Nothing beyond v participates in a solve. -/
def Faithful (p : Budget) (v : Nat) (c : Curve) :=
  ∀ n, n ≤ v → ∃ xs, Best p n xs ∧ c.amount n = xs.sum

def profile {p : Budget} {s : Plan.State} {v : Nat} (ok : Plan.build p v = .ok s) :
    Curve where
  amount n := Marks.fee s.rows (min n v)
  mono := by
    intro i j le
    obtain ⟨good,size⟩ := Plan.success ok
    exact (Marks.orderIff good.valid (by omega) (by omega)).mpr (by omega)

variable {p : Budget} {s : Plan.State} {v n : Nat} {c : Curve}

theorem faithful (ok : Plan.build p v = .ok s) : Faithful p v (profile ok) := by
  intro i le
  obtain ⟨good,size⟩ := Plan.success ok
  obtain ⟨xs,best,cell⟩ := good.valid i (by omega)
  refine ⟨xs,best,?_⟩
  simp only [profile,Nat.min_eq_left le,Marks.fee,cell,Plan.entry]

theorem agrees (valid : Faithful p v c) (le : n ≤ v) :
    c.amount n = baseline p n := by
  obtain ⟨xs,best,eq⟩ := valid n le
  rw [bestCost best,eq]

theorem baselineExists (possible : ∃ xs, Valid p v xs) :
    ∃ c, Faithful p v c := by
  obtain ⟨_,ok⟩ := Plan.existsBuild.mpr possible
  exact ⟨_,faithful ok⟩

end Regret

end RCompress.LZ.Reservation
