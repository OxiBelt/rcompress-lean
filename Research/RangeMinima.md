# Aligned range minima for priced DEFLATE paths

The [interval solver](Shortest.md) and [learned-price solver](Reprice.md)
reduce the match search to at most one source per length. On repetitive
data, there can still be 256 such lengths in one row. How often can
a single suffix-table read replace a whole group of these prices?

## Reduction and tie semantics

For one source d and start i, the recurrence at length n uses

```text
L(n) + D(d) + suffix[i+n]
```

Inside a constant run of L intersected with a source interval,
the first two terms are constant. The leftmost suffix minimum
therefore suffices. A strict comparison against the incumbent keeps
the literal or an earlier interval on ties. Within a group, use the
left minimum on ties. A right-biased query can preserve the optimum
value but change a token, the subsequent histogram and ultimately
the final bytes.

[FeeRuns](../RCompress/Core/FeeRuns.lean) computes a maximal constant
run starting at every length by one backward scan. Store the price and
the number of additional lengths with the same price. For fixed DEFLATE
the runs restricted to 3 through 258 have the following inclusive ends.

| End | 10 | 18 | 34 | 66 | 114 | 130 | 257 | 258 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Length fee | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 8 |

The trained layout changes at every new set of prices and can have
equal adjacent fees across code boundaries. The proof makes no
assumption about the shape of this function. Split a surviving
source interval by the run ends. An interval narrower than the
group width can bypass the run table and retain its scalar loop.

## Backward schedule

Let B be a positive group width and H the maximum copy length.
Widths of zero in the executable select B = 1. Index suffixes by
absolute uncompressed position, including the preset. Partition
indices into aligned groups [kB,(k+1)B). Each record stores an
absolute index and its suffix price.

1. Insert the zero-cost terminal at N and descend through the input.
   An incomplete rightmost group may contain an arbitrary placeholder.
   It is never read as a complete group.
2. With the entry at j computed, reset a carry record when
   j mod B = B−1. Otherwise combine this entry on the left with
   the carry. Write the completed minimum into a circular array
   only for j mod B = 0.
3. Keep floor(H/B)+1 array records. The slot for aligned j is
   (j/B) mod array length. The separate carry is one more record.
4. At row i, before inserting its own answer, price a constant
   run by directly scanning its leading fragment, visiting one
   cached record per complete group and directly scanning the
   trailing fragment. Recover the token length by subtracting i
   from the absolute winning index.

[Rolling](../RCompress/Core/Rolling.lean) proves that distinct aligned
starts within the horizon occupy different slots. Its invariant
requires complete groups to be valid only while all their positions
are in the computed suffix. Updates can change the new row without
affecting the established values. [MinGroup](../RCompress/Core/MinGroup.lean)
proves associativity and the earliest minimum property.
[GroupScan](../RCompress/Algorithms/GroupScan.lean) and
[SegmentScan](../RCompress/Algorithms/SegmentScan.lean) prove the exact
effect of a group on any incumbent and extend it to a whole interval.
[RangeTable](../RCompress/Algorithms/RangeTable.lean) equates the
complete table, including every first token, to the ordinary
backward iteration. The independent local optimality certificate
therefore carries over without a second optimality assumption.
[FastDeflate](../RCompress/Formats/Deflate/FastDeflate.lean) applies the
construction to fixed and guided dynamic pricing. It proves identical
serialized bytes for all group widths and exploration schedules.

## Cost equations

For a constant-price query of length r starting at suffix j, let
a = min(r,(B−j mod B) mod B), q = floor((r−a)/B) and b = (r−a) mod B.
The [layout proof](../RCompress/Core/MinLayout.lean) gives

```text
reads = a + q + b = r − (B−1)q
reads ≤ min(r, 2(B−1) + floor(r/B))
```

For N input positions plus the terminal, exactly
N+1−floor((N+1)/B) carry comparisons and floor(N/B)+1 aligned writes
are charged. The exact saving in score comparisons is (B−1)Q minus
the carry comparisons, where Q sums group accesses over all priced
intervals. [RangeCost](../RCompress/Cost/RangeCost.lean) proves these
identities, including bypass and segmentation, and the break-even
inequality. The number of price reads never exceeds the original
number of considered lengths before setup. A conservative asymptotic
bound for a row with P constant-price fragments is O(PB+H/B)
query work plus the work of discovering the source intervals.
The auxiliary group storage is O(1+H/B), in addition to the H+1
run descriptors and the original N+1 suffix records. There is no
claim that the entire compressor fits in the group cache.

The [experiment](../RangeStudy.lean) tracks four Pareto coordinates
independently for every input and tariff.

* Score comparisons count candidate and carry comparisons. Loop
  branches, run-building equality tests and fee comparisons are
  separate from these.
* Logical loads count a suffix or group record as one read, plus
  one length price per direct length or run descriptor. A trained
  table also charges 259 reads to build the run descriptors.
* Logical stores count circular writes and initialization of the
  hit records, plus 259 trained descriptors.
* Hit records count the circular capacity plus one carry. A dynamic
  table always has 259 descriptors in addition to that number.

The fixed case models a reusable precomputed run table. The generic
Lean solver also works with a freshly built fixed table. For cold
setup add 259 loads, 259 stores and 258 adjacent price comparisons.
Every trained construction also has 258 such comparisons outside
the score count. Values are model events. They exclude common
hash and token costs, division, address arithmetic, register
spills and allocation. The data label width 0 denotes the original
uncached solver, distinct from a width argument to the executable.

## Observations

[Canterbury](Data/Range.csv) uses 65,536 slots, depth 16 and either
the initial fixed pass or the first strict reparse. The latter uses
the [guided distance order](PriceOrder.md). The rows below sum
score comparisons across eleven files.

| Width | Fixed | Trained | Extra hit records |
|---:|---:|---:|---:|
| Scalar | 50,360,044 | 50,360,044 | 0 |
| 2 | 29,334,199 | 32,716,153 | 131 |
| 4 | 24,162,862 | 28,370,743 | 66 |
| 5 | 24,744,323 | 28,305,147 | 53 |
| 8 | 28,714,329 | 30,292,416 | 34 |
| 64 | 47,340,437 | 52,944,413 | 6 |

Totals are strongly influenced by ptt5. At width 5 its fixed count
falls from 38,684,197 to 14,037,231. Most text inputs prefer much
smaller groups on this coordinate. The trained kennedy.xls and
plrabn12.txt cases favor the scalar count over every tested width.
The [synthetic ramp](Data/RangeSynthetic.csv) of length 16,384
has only two full group accesses at width 4 in the trained pass.
Its score comparisons rise from 2,397 to 14,680. This is a reason
to study demand-driven construction. No deployment width follows
from these totals.

## Reproduce and hand off

Follow [the corpus protocol](Corpus.md). From the repository root run

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe RangeStudy | cmp - Research/Data/RangeSynthetic.csv
lake exe RangeStudy .research-cache/corpus/*.bin | cmp - Research/Data/Range.csv
v=.lake/build/bin/Vectors
for f in .research-cache/corpus/*.bin; do
  "$v" dp-fixed 16 < "$f" > "$f.dp16.raw"
  "$v" reprice best 16 < "$f" > "$f.reprice.best"
  for b in 4 8 16; do
    "$v" range fixed 16 "$b" < "$f" | cmp - "$f.dp16.raw"
    "$v" range mixed 16 "$b" < "$f" | cmp - "$f.reprice.best"
  done
done
```

All 66 comparisons against earlier decoded vectors passed. The
[tests](../Checks/RangeMinima.lean) exercise wraparound, partial final
groups, width 1, widths above the horizon, equality of all suffix
records and mixed schedules. A future implementation should retain
an absolute position or a provably unambiguous relative index,
respect group alignment even across a preset, and include the
terminal in the update schedule. Checked arithmetic is still needed
for prices involving unavailable codes. A saving in logical record
accesses does not establish a saving in bytes transferred or in
elapsed time.
