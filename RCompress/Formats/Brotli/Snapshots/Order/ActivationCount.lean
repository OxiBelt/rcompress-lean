import RCompress.Formats.Brotli.Snapshots.Order.BitPopulation

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

/-- Active prefix keys in work proportional to the sum of their distinct sizes. -/
def lookups (n : Nat) := ((List.range (bits n)).map fun d => binom n (2^d)).sum

theorem activation (n m : Nat) : (if active n m then 1 else 0) =
    ((List.range (bits n)).map fun d => if cardinal n m = 2^d then 1 else 0).sum := by
  have h := (sparse n 0 m).symm.trans (allOrNone n 0 m)
  simpa [contains] using h

theorem exactQueries (n : Nat) : queries n = lookups n := by
  rw [queries,indicator]
  simp only [activation]
  rw [sum_swap (List.range (2^n)) (List.range (bits n))
    (fun m d => if cardinal n m = 2^d then 1 else 0)]
  apply congrArg (List.sum (α := Nat))
  apply List.map_congr_left
  intro d _
  rw [←census,population,indicator]
  simp

theorem fastBudget (n : Nat) : lookups n ≤ 2^n := by rw [←exactQueries];exact budget n

theorem activeSizes :
    queries 0 = 0 ∧ queries 1 = 0 ∧ queries 8 = 106 ∧
    queries 15 = 7920 ∧ queries 16 = 14826 := by
  simp only [exactQueries]
  decide +kernel

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
