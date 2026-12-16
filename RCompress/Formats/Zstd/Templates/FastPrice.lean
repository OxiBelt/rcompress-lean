import RCompress.Formats.Zstd.Templates.PriceStarts

namespace RCompress.Zstd.Templates
open Wire Huffman

open Reduction

theorem constantPrice (a : Pairs.Origin) :
    Alternating.quote (selected (group a)) (Pairs.weights a) = some (bound a) := by
  obtain ⟨m,le,hit⟩ := inheritPrice (domain a) (witnesses (group a))
  have lower := ascending (begins a) (starts (group a)) hit
  exact hit.trans (congrArg some (Nat.le_antisymm le lower))

theorem constantSize (a : Pairs.Origin) : (fastHeader a).length = bound a := by
  obtain ⟨_,eq,_,len⟩ := Alternating.extract (constantPrice a)
  rw [fastHeader,eq,Option.getD_some,len]

theorem minimumFresh {a : Pairs.Origin} {xs : Bytes}
    (valid : Pairs.Valid a xs) :
    (fastHeader (earliest xs)).length ≤ (fastHeader a).length := by
  rw [constantSize,constantSize]
  exact monotoneCap (below valid).1

theorem measured (a : Pairs.Origin) :
    (fastHeader a).length ≤ (FSE.Sparse.send true (Pairs.weights a)).length ∧
    (fastHeader a).length + (Power.baseline a-bound a) =
      (FSE.Sparse.send true (Pairs.weights a)).length := by
  rw [Power.existing,constantSize]
  have := pointwise a
  omega

end RCompress.Zstd.Templates
