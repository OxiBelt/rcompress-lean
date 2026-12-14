import RCompress.Formats.Zstd.GridCeiling
import RCompress.Formats.Zstd.WindowNeed

namespace RCompress.Zstd.Grid
variable {a : Need}

theorem below (a : Need) (r : WindowRule) : a.floor r ≤ a.both := by
  cases r <;> simp only [Need.floor,Need.both] <;> omega

theorem price (close : a.Close) (r : WindowRule) :
    ceiling a.both = ceiling (a.floor r) +
      if a.floor r < a.both ∧ windowSize (ceiling (a.floor r)) = a.floor r then 1 else 0 := by
  have le := below a r
  have near := close.cost r
  by_cases higher : a.floor r < a.both
  · rw [show a.both = a.floor r+1 by omega,jumps]
    simp
  · rw [ite_eq_right (by omega),Nat.add_zero,Nat.le_antisymm (by omega : a.both ≤ a.floor r) le]

theorem robust_http (close : a.Close) (r : WindowRule)
    (base : ceiling (a.floor r) ≤ 104) :
    104 < ceiling a.both ↔ a.floor r = httpMax ∧ a.both = httpMax+1 := by
  rw [at_http] at base
  have limit := at_http (n := a.both)
  have near := close.cost r
  omega

theorem cap_exact {n m : Nat} :
    (∃ b, choose n m = some b) ↔ ceiling n < 256 ∧ windowSize (ceiling n) ≤ m := by
  unfold choose
  simp

theorem least_http {n : Nat} : (∃ b, choose n httpMax = some b) ↔ n ≤ httpMax := by
  rw [cap_exact,← http,order,← adjoint]
  omega

theorem switch_examples :
    choose 8388608 httpMax = some 104 ∧ choose 8388609 httpMax = none ∧
    choose 8388609 9437184 = some 105 ∧
    windowSize 105 = 9437184 ∧
    choose 4123168604161 (2^64) = none := by decide +kernel

end RCompress.Zstd.Grid
