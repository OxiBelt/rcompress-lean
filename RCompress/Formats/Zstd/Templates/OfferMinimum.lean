import RCompress.Formats.Zstd.Templates.BypassPricing

namespace RCompress.Zstd.Templates
open Wire Huffman

variable {xs : Bytes} {old : Option Book} {p : Plan}

theorem noLarger (base : Literals.Scheme) (ok : p.valid old xs) :
    (quick base old xs).size ≤ (p.write xs).length := by
  obtain ⟨v,hit,le⟩ := localBest ok
  change ((fast base).select old xs).size ≤ _
  rw [fast_eq,price_eq _ _ _ hit,Plan.length]
  omega

theorem compete (base : Literals.Scheme) (a : Pairs.Origin) (old : Option Book)
    (live : Pairs.Valid a xs) (desc : Bytes) (small : (Reduction.fastHeader a).length ≤ desc.length)
    (four : Bool)
    (ok : Literals.Encodable xs.length
      (desc.length+(Literals.packStreams (Pairs.book a) four xs).length) four) :
    (quick base old xs).size ≤ (Literals.fresh (Pairs.book a) desc four xs).length := by
  have limit := noLarger (p := ⟨a,true⟩) (old := old) base ⟨live,by simp⟩
  have price := Literals.optimistic 2 ok
  have eq : (Literals.packStreams (Pairs.book a) (Literals.layout xs.length) xs).length =
      size xs.length := by rw [← packed live,streamSize]
  simp only [Literals.fresh,List.length_append]
  rw [Literals.quote,eq] at price
  simp only [Plan.length,Plan.bill,Plan.overhead,Plan.tree,↓reduceIte] at limit
  omega

theorem oldClass (base : Literals.Scheme) (a : Pairs.Origin) (old : Option Book)
    (live : Pairs.Valid a xs) (desc : Bytes) (alt : FSE.Sparse.Rival (Pairs.weights a) desc)
    (four : Bool)
    (ok : Literals.Encodable xs.length
      (desc.length+(Literals.packStreams (Pairs.book a) four xs).length) four) :
    (quick base old xs).size ≤ (Literals.fresh (Pairs.book a) desc four xs).length :=
  compete base a old live desc (Nat.le_trans (Nat.le_add_right ..) (Reduction.advantage alt))
    four ok

end RCompress.Zstd.Templates
