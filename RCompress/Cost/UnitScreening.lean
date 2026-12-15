import RCompress.Formats.Deflate.TrimmedPrices
import RCompress.Formats.Deflate.ShortFloor

namespace RCompress.Deflate.Describe.Obligation

/-- Share the single arithmetic pass across all three correction terms. -/
def fastBound (b : Dynamic.Books) :=
  let xs := b.literals++b.distances
  let fee := (Number.Cut.price unitRate xs).getD 0
  let first := starts none xs
  let base := 14 + 3*extent first + fee
  let lower := fun ws => base + minimum ws - ws.length
  max (max (max 83 (lower first)) (lower (changes none xs))) (lower (list xs))

theorem equal (b : Dynamic.Books) : fastBound b = proposed b := by
  simp only [fastBound,Number.Cut.quoted (by decide : unitRate 18 ≤ 7) (Finite.small b)]
  rfl

theorem safe {b : Dynamic.Books} {bits : Wire.Bits}
    (h : Dynamic.HeaderSpec .complete b bits) : fastBound b ≤ bits.length := by
  rw [equal]
  exact complete h

end RCompress.Deflate.Describe.Obligation
