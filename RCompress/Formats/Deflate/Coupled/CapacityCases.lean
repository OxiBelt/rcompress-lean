import RCompress.Formats.Deflate.Coupled.DetailedCensus
import RCompress.Formats.Deflate.Coupled.RefinedRent

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

def Levels (k cost : Nat) :=
  k = 2 ∧ cost ≤ 23 ∨ k = 4 ∧ cost ≤ 27 ∨ k = 8 ∧ cost ≤ 31 ∨ k = 16 ∧ cost ≤ 35

def Bounds (s : Totals) (j k : Nat) :=
  s.longs = 2 ∧ quota s j ≤ 25 ∧ (2 ≤ s.direct →
    quota s j ≤ 17 ∨
    (k = 8 ∧ s.zeros = 0 ∧ quota s j ≤ 24) ∨
    (k = 8 ∧ j = s.zeros ∧ quota s j ≤ 18))

set_option maxHeartbeats 1200000 in
theorem sizes {s : Totals} {j k c : Nat} {p : Prices}
    (fit : p.fits) (live : s.live p) (price : s.bill p+3*j ≤ c)
    (seen : 0 < s.direct) (long : 2 ≤ s.longs) (short : j ≤ s.zeros)
    (lower : k ≤ s.direct+6*s.repeats)
    (both : k = 2 ∨ 2*k ≤ s.direct+6*s.repeats ∨ 0 < s.zeros ∨ 3 ≤ s.longs)
    (levels : Levels k c) : Bounds s j k := by
  have basic := premium fit live (Nat.le_refl _) seen long
  have stronger (d : 2 ≤ s.direct) (r : 2 ≤ s.repeats) (z : 1 ≤ s.zeros)
      (more : 5 ≤ s.direct+s.repeats) :
      s.direct+3*s.repeats+8*s.longs+s.zeros+8 ≤ s.bill p := by
    have := exactTax fit live seen (by omega) (by omega) z
    have := eight d r long z more
    omega
  unfold Bounds quota
  unfold exposure at basic
  rcases levels with a|a|a|a
  · omega
  · omega
  · omega
  · omega

end RCompress.Deflate.Coupled.Band
