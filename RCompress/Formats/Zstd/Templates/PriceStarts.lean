import RCompress.Formats.Zstd.Templates.FrameWriter

namespace RCompress.Zstd.Templates
open Wire Huffman

open Reduction

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem starts : ∀ j : Reduction.Band,
    Alternating.quote (selected j) (Pairs.weights (beginAt j)) = some (expected j) := by
  decide +kernel

theorem ascending {d : FSE.Description} {a b : Pairs.Origin} {n m : Nat}
    (le : a.val ≤ b.val)
    (x : Alternating.quote d (Pairs.weights a) = some n)
    (y : Alternating.quote d (Pairs.weights b) = some m) : n ≤ m := by
  obtain ⟨k,lim,e⟩ := inheritPrice le y
  rw [x] at e
  cases e
  exact lim

end RCompress.Zstd.Templates
