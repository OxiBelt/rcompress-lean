import RCompress.Formats.Brotli.Snapshots.Order.RangeIntegration

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Total support calls by the independent page-price filter. -/
def taps (len : Nat) (us : List Nat) :=
  (us.map fun u => Page.amount (8*u) len).sum

/-- Count positive pairs (i,j) with i ≤ k and i*j ≤ m. -/
def pairs (m k : Nat) := ((List.range k).map fun i => m/(i+1)).sum

theorem pageCount {len : Nat} (pos : 0 < len) (u : Nat) :
    Page.amount (8*u) len = budget len/u + 1 := by
  rw [Page.amount,ite_eq_right (by omega : len ≠ 0),budget,Nat.div_div_eq_div_mul]

theorem nextPair (m k : Nat) : pairs m (k+1) = pairs m k + m/(k+1) := by
  rw [pairs,pairs,List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]

theorem count {len : Nat} (pos : 0 < len) (k : Nat) :
    taps len (upto k) = k+pairs (budget len) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq : upto (k+1) = upto k ++ [k+1] := by
      simp [upto,List.range_succ]
    unfold taps at *
    rw [eq,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
      pageCount pos,ih,nextPair]
    omega

theorem total (len : Nat) :
    taps len (periods len) = budget len + pairs (budget len) (budget len) := by
  cases len with
  | zero => rfl
  | succ len => exact count (Nat.succ_pos _) (budget _)

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
