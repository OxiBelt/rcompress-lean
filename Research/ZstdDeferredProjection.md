# Recover every viable pending state from 56 bits

## Apply the codec to live graph rows

The [seven-byte inverse](ZstdDeferredWidth.md) uses
a valid expansion and an allowance bound. A live row
in the clipped graph has both. Lift its route to the
original graph, use the semantic suffix relation and
recover the pending list by deterministic pricing.
[DeferredProjection](../RCompress/Formats/Zstd/Reverse/DeferredProjection.lean) proves that the corresponding unsigned integer
fits in 56 bits, so conversion to a 64-bit carrier
preserves it exactly.

When comparing candidates in a single row, compare
the compact length state and the offset key to decide
encoding-state equality. Price and decoder room still
participate in the dominance test itself. The active
cap must be the same on both sides.

[UKeyedStudy](../UKeyedStudy.lean) reconstructs 4,168 labels across 24 requests.
At cap eight, the final binary case has 1,814 retained
entries over all positions with 199 distinct codes.
Reproduce [UKeyed](Data/UKeyed.csv) with `lake exe UKeyedStudy | cmp - Research/Data/UKeyed.csv`. The final column charges
seven serialized offset bytes per retained entry across
all positions. It does not count simultaneous resident
memory or imply that Lean stores the list in that form.
