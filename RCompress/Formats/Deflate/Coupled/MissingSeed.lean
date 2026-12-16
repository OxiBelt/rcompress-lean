import RCompress.Formats.Deflate.Coupled.ResidualBounds

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

open RCompress.Deflate.Dynamic.Floor

variable {p : Prices} {i c d j k : Nat} {s t : Totals}

theorem slots (left : Gap p i c s j) (right : Gap p (255-i) d t k)
    (longs : s.longs+t.longs = 2) :
    slack i ≤ 6*(s.repeats+t.repeats)+(s.zeros+t.zeros)+9*(j+k) := by
  have l := left.reach
  have r := right.reach
  unfold slack edge Pairs.excess
  by_cases low : s.longs = 0
  · omega
  by_cases hi : t.longs = 0 <;> omega

theorem seed (left : Gap p i c s j) (right : Gap p (255-i) d t k)
    (lo : 0 < i) (hi : i < 255)
    (longs : s.longs+t.longs = 2) (same : s.repeats+t.repeats = 1)
    (no : s.zeros+t.zeros = 0) :
    s.longs = 1 ∧ t.longs = 1 ∧ Pairs.excess i ≤ 6 := by
  have l := left.reach
  have r := right.reach
  have a := left.seedZero lo
  have b := right.seedZero (by omega)
  have x := left.short
  have y := right.short
  unfold Pairs.excess
  omega

end RCompress.Deflate.Coupled.Pairs
