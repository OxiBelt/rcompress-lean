# An independent physical product oracle

## Exhaustive control

[PhysicalOracle](../RCompress/Formats/Zstd/Joint/PhysicalOracle.lean) calls the independent legal-token enumerator. For each
path it serializes the actual two sections and computes the
Cartesian product of allowed dependency rewrites and direct
issue cuts. The oracle erases equal prices and performs
pairwise Pareto tests. Its membership proof uses the two
enumerator characterizations, with no pricing recurrence.

The [search theorem](ZstdStoredSearch.md) then gives price-set
equality with positive width, full search depth and the
block-local source limit. The oracle is intentionally expensive.
For P complete labelled products and D distinct prices, the
final elimination alone uses at most D² ordered comparisons,
in addition to list deduplication. Storage of the exhibited
product is linear in P beyond the token and schedule generators.

## Short exhaustive results

[ZOracleStudy](../ZOracleStudy.lean) covers all 255 binary strings through seven bytes at
widths two, four and eight. The 765 requests produce 188,607
labelled cases, 5,751 distinct prices counted per workload
and 777 frontier pairs. All three pricing stages are separate.
The serializer defines bytes, the oracle computes minimality,
and the compact search supplies the witnesses for comparison.

For 162 requests, repricing the retained variable-bit solutions
misses at least one efficient physical price. That count concerns
the returned witnesses. A proof of a strict loss for every
possible tied representative is stronger and needs separate
evidence. Reproduce [ZOracle](Data/ZOracle.csv) with `lake exe ZOracleStudy | cmp - Research/Data/ZOracle.csv`.
