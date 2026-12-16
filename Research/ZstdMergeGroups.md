# Transfer entropy savings through the token fold

## Why the earlier command list stays aligned

Every copy at distance d leaves the auxiliary anchor
with first slot d. Applying the next update for d is
idempotent. The [predicted value](ZstdAnchorAlias.md)
of the immediately following same-distance copy is one.
These facts hold even for anchors with duplicates.

[MergeGroups](../RCompress/Formats/Zstd/Reverse/MergeGroups.lean) inducts on coalescing. A literal increases the
pending length. A preserved copy prepends the same
predicted command to both suffixes. In a merge, first
reduce the suffix and prepend the common copy. The
first two predicted commands now have exactly the form
required by the [local saving](ZstdMergeTransfer.md).
Composition adds the credit. The output-length premise
also keeps the combined match inside the band table.

## A comparison with duplicate histories

[UGroupsStudy](../UGroupsStudy.lean) checks 378 paths for each of three initial
repeat triples. Every set removes 2,079 commands and
has a 30,638-bit total reduction before final byte
rounding. Reproduce [UGroups](Data/UGroups.csv) with `lake exe UGroupsStudy | cmp - Research/Data/UGroups.csv`. The repeated
totals describe this sample. They do not give an
initial-state independence theorem. This comparison
still concerns hypothetical prices and needs separate
realizability of the chosen final trace.
