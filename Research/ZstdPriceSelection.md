# Route reduced states through the grouped circular table

## Composition

Use the compact header projection and the
[54-bit offset key](ZstdPricePacked.md) as input to
the compatible comparison code. Hash collisions
cannot affect the price answer or selection order.
[PriceSelection](../RCompress/Formats/Zstd/Reverse/PriceSelection.lean) lifts [stable grouping](WaveGroupedRing.md)
to the reduced pricing engine and proves ordered
plan equality with that engine's list version.

The normalized and unreduced state machines can
collapse different states at intermediate positions.
Their common guarantee is equality of efficient frame
prices. For a fixed path, actual offsets are rebuilt
from the canonical token trace.

[IGroupStudy](../IGroupStudy.lean) checks three cutoffs at depth three, history
twelve and a mixture of short sources. All 57 actions,
including 42 compressed ones, were common to the two
implementations. Every inspected selected offset code
decodes to its reduced pattern. Reproduce [IGroup](Data/IGroup.csv)
with `lake exe IGroupStudy | cmp - Research/Data/IGroup.csv`. The observed witness equality does not add
an extra requirement to the price equivalence proof.
