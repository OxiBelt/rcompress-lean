# Index every supported learned distance cost

## Derive an ordered index without sorting distances

Scan at most thirty code widths and collect the actual
positive charges. Find the first missing number in one
through six. The [Kraft argument](DeflateDistanceHole.md)
guarantees success. For an active price p below the
hole use p−1. Above the hole use p−2. Reverse with
the same gap. [DistanceOrdinal](../RCompress/Formats/Deflate/Learned/DistanceOrdinal.lean) proves both directions, bounds
and preservation of equality and order. Symbols at
equal cost share an index.

[JIndexStudy](../JIndexStudy.lean) trains on nine finite histograms. Its last
sample has sixteen active symbols and six distinct
prices. Reproduce [JIndex](Data/JIndex.csv) with `lake exe JIndexStudy | cmp - Research/Data/JIndex.csv`. An unoccupied
table reports zero as the peak index sentinel.
The index is meaningful only for supported symbols.
Keep unsupported paths separate and recompute the
gap after changing the book.

A direct setup needs one width scan and at most six
membership queries in a thirty-element list. Cache
the gap across match candidates. Collapsing equal
prices to a single distance also requires a decoder
dominance argument.
