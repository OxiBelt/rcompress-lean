# Share one 318-position budget across all run classes

A [thirty-bit single-width minimum](DeflateStatisticMinimum.md)
cannot simply be multiplied by the number of widths. The
responses share the same finite input. Occupying positions
for one width consumes opportunities for every other one.
This gives a direct way to rank the combined information.

## Positive and zero contributions

[DBatchModel](../RCompress/Formats/Deflate/DBatchModel.lean)
concatenates seven coordinates for each of the fifteen positive
widths. Each contributes its own mass. The combined charge
plus the zero width mass is bounded by the input length.
At 318 positions the [weighted rank](WeightedCompositionRanks.md)
for the positive part fits in 172 bits. Equal ranks are
equivalent to equal positive-group charges at all prices.
They do not identify the zero runs. A checked example gives
identical positive coordinates for [1,0,1] and [1,0,0,1].

[DGapsModel](../RCompress/Formats/Deflate/DGapsModel.lean)
stores multiplicities of zero runs of lengths 1 through 17.
For longer runs store the nonnegative gaps of the sorted
lengths starting at 18. If p lengths are long, the gaps
have weights p,p−1,…,1 because an earlier gap shifts every
later length. Reserve 18p positions first. There are at most
17 long runs. Reconstruction gives the exact multiset,
including repeated equal lengths. Their order is intentionally
elided. The runs [17,18] and [18,17] have the same coordinates,
while [1,17] and [18] do not.

## One numbering and one grid

[PackedPrices](../RCompress/Formats/Deflate/PackedPrices.lean)
partitions by p and assigns disjoint consecutive intervals.
Within each interval concatenate the zero and positive
coordinates at residual budget 318−18p. The endpoint of the
last interval is less than 2^181. `Bucket.meaning` states
the precise equivalence for all input lengths up to 318.
The zero groups must agree as multisets and each positive
group as a function of price. This is a sufficient cache key
for pricing. It cannot reconstruct ordered header bits.

Increasing p prepends a coordinate. Hence all partitions use
suffixes of the largest grid. There are 44,660 natural-number
cells, plus a base per partition. The proof identifies the
offset 18p and the starting row 17−p. A 181-bit stored key
needs 23 whole bytes if individually aligned. The preparation
grid contains large counts and does not have that footprint.
Use enough accumulator precision for each term. If memory
is the limiting resource, compare simpler keys before adopting
the full rank. Construction and lookup costs are independent
of the information bound.

## Replay

[DBatchStudy](../DBatchStudy.lean) checks the positive projection.
[DGapsStudy](../DGapsStudy.lean) covers nine lengths including
the threshold and a separate 17-run family with repeated lengths. [DZipStudy](../DZipStudy.lean) checks
7,120 vectors against the exact pair of reference keys. The
largest grid and stripe sets reach 181 bits. This attains the
reported code width, without proving that every other encoding
needs the same number of bits.

Reproduce the [positive](Data/DBatch.csv), [zero](Data/DGaps.csv)
and [joint](Data/DZip.csv) results with

```bash
set -eo pipefail
lake exe DBatchStudy | cmp - Research/Data/DBatch.csv
lake exe DGapsStudy | cmp - Research/Data/DGaps.csv
lake exe DZipStudy | cmp - Research/Data/DZip.csv
```
