import RCompress.Algorithms.Checkpoint.RelativeBudget

namespace RCompress.LZ.Checkpoint
open Credit

variable {p : Limits} {h x : Bytes} {ts : List Token} {r b : Nat}

theorem noExpiry (ok : Expands p h ts x) (fits : b+x.length ≤ p.window) :
    (effort p.window ts b).1 = ts.length := by
  induction ok generalizing b with
  | nil => rfl
  | @cons h t ts y z first later ih =>
    rw [List.length_append] at fits
    have positive := first.positive
    rw [effort,ite_eq_right (by omega : ¬p.window ≤ b)]
    simp only [List.length_cons]
    rw [ih (by rw [← first.size];omega)]
    omega

/-- Residual shifting alone never improves the first component. -/
theorem unchanged (ok : Expands p h ts x) (cap : r ≤ p.window) (n : Nat) :
    (effort p.window ts (live n r ts)).1 = (effort p.window ts 0).1 := by
  by_cases zero : live n r ts = 0
  · rw [zero]
  · have fit : live n r ts + x.length ≤ p.window := by
      unfold live residual at *
      rw [count ok] at zero ⊢
      omega
    rw [noExpiry ok fit,noExpiry ok (by omega : 0+x.length ≤ p.window)]

end RCompress.LZ.Checkpoint
