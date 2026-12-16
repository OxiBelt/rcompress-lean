# Two sets of shifted endpoints suffice

## A comparison over the whole prefix

Use the [stable segments](ZstdPendingBands.md) on both operands.
For each p ≤ i, let q be the larger of their two covering lower
endpoints. Then q ≤ p and it is a listed point, even if the
lists are disordered or contain repeats. The state pair and
both delayed fees stay equal at q and p. Both labels acquire the
same 8(p−q) additional bits. The class penalty is unchanged.

[PendingIndex](../RCompress/Formats/Zstd/Joint/PendingIndex.lean) proves both directions. No witness is required outside
the admissible prefix. The index keeps at most 1+36+36 entries,
using linear table work and scratch in the number of bands.
This bounds label comparisons. Each resolution still does its
own lookup. The proof of `Test.unique` upgrades the [parser
contract](ZstdPendingSearch.md) to equality of complete outputs
under comparator replacement, even when witnesses tie.

## When to avoid an index

[ZIndexStudy](../ZIndexStudy.lean) includes real parse pairs, artificial charges, terminal
runs and a sentinel beyond the table. The 117 comparisons give
identical decisions. With horizon 131,072 the potential comparison
counts across the nine cases are 585 indexed, 342 distinct and
1,179,657 exhaustive. At horizon zero they are 144, nine and
nine. The slots count before early exit. Comparing only at zero
also gives false accepts later in the sweep.

Reproduce [ZIndex](Data/ZIndex.csv) with `lake exe ZIndexStudy | cmp - Research/Data/ZIndex.csv`. A caller should avoid materializing
the saturated zeros for short prefixes. Filtering duplicate
values requires its own cost accounting. Simple direct scanning
can instead win by construction on sufficiently short prefixes.
