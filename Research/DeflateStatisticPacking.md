# Fit a positive-width response into thirty bits

Start from the [seven counts](DeflateSevenProbes.md) of a
single nonzero width. The counts obey constraints that are lost
by assigning a separate bit field to each component.
[DRangeModel](../RCompress/Formats/Deflate/DRangeModel.lean)
derives a feasible-coordinate representation with an explicit
inverse. [Weighted numbering](WeightedCompositionRanks.md)
then supplies the rank primitive.

## Change of variables

Write F for the fixed coefficient, a through e for the
residues of one through five and G for full groups of six.
Let R = a+b+c+d+e. Valid banks satisfy R ≤ F, a+b ≤ G
and F = 0 implies G = 0. Replace F by F−R and G by G−a−b.
The seven new counts are nonnegative. Their width mass has
prices [1,8,9,4,5,6,6]. The additional six on the first
two residual types accounts for the earlier complete group
needed to repair a short remainder.

Exactly one kind of hole remains. With the first six
coordinates zero, a positive last coordinate would imply
a repeat without an initial direct width. These holes have
raw ranks 1 through floor(n/6). Keep the all-zero record
and subtract floor(n/6) with natural subtraction to encode
the rest. Add it back only for positive indices. The proof
includes both inverses, density and realizability without
the global book constraint. For n = 318, the 1,921,277,606
raw states leave 1,921,277,553 after excluding the 53 holes.

## Pay for separating runs

[PriceStatistics](../RCompress/Formats/Deflate/PriceStatistics.lean)
charges the width mass plus R. Every such residual requires
a distinct run. Consecutive maximal runs of a fixed width
need a separator, except at the initial boundary. Thus the
charge is at most the number of transmitted widths plus one.
A binary word of length 318 actually reaches 319. That
tightness claim concerns a word, without requiring a complete
alphabet. The new prices are [1,9,10,5,6,7,6].

The corrected count at 319 is **943,071,714**. The cached
index therefore fits thirty bits. Equal indices are equivalent
to equality of every price on the given positive width in
count-valid DEFLATE alphabets. The count measures this
envelope. Some indices can still describe inputs impossible
under additional wire conditions.

Use a precomputed 8 by 320 table of counts. A forward rank
uses fourteen indexed counts and the hole adjustment. Check
the coordinate domain when accepting externally supplied
statistics. The inverse is total but does not make arbitrary
bit patterns valid. Compare these table reads and storage
against direct counter comparison for the target workload.

## Evidence

[DRangeStudy](../DRangeStudy.lean) enumerates every run
composition through budget 13, then samples 257 indices
at each of six larger budgets. [DGuardStudy](../DGuardStudy.lean)
checks every binary word through length 16 and another
1,025 at length 318, including the tight example.
Replay the [domain table](Data/DRange.csv) and
[separator table](Data/DGuard.csv) with

```bash
set -eo pipefail
lake exe DRangeStudy | cmp - Research/Data/DRange.csv
lake exe DGuardStudy | cmp - Research/Data/DGuard.csv
```
