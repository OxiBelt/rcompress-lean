import RCompress.Formats.Zstd.Huffman.Reduction.OriginOrder

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def last : Bytes := [13,224,29,201,110,178,155,236,38,1,0,0,0,233]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fixture : WeightSpec (Pairs.weights 240) last := by
  have eq : readWeights last = some (Pairs.weights 240,[]) := by decide +kernel
  obtain ⟨bytes,h,wire⟩ := weights_iff.mp eq
  rw [List.append_nil] at wire
  exact wire ▸ h

theorem fourteen (a : Pairs.Origin) : price a ≤ 14 := by
  have le : a.val ≤ (240 : Pairs.Origin).val := by change a.val ≤ 240;omega
  exact Nat.le_trans (monotone le) (costBound 240 fixture)

theorem guarded (a : Pairs.Origin) :
    (header a).length ≤ 14 ∧ (header a).length ≤ (Alternating.small a).length := by
  rw [(winnerVector a).2.1]
  exact ⟨fourteen _,(winnerVector a).2.2.2 _ (witness a).1⟩

end RCompress.Zstd.Huffman.Reduction
