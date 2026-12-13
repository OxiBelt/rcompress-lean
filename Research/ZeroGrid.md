# Sharing exact zero-run costs across codebooks

[Exact joint header search](JointHeader.md) solves many related
zero-run problems. The expensive dimension is code 18. Its 128 extra
values cover lengths 11 through 138, yet all cost the same number of
bits at a fixed code price. We eliminate this dimension from the
inner dynamic program and recover it as four price alternatives.

## Factorization

Fix the prices of symbols 0, 16, 17. Let c be the variable code
length of symbol 18, with c = 0 meaning disabled. Consider an initial
run of N zeros and exactly k uses of the long command. Deleting those
commands leaves m zeros described by the other symbols with

```text
m + 11k ≤ N ≤ m + 138k.
```

When k is zero, the short plan must start without a previous width.
Otherwise the long commands can go first. The short plan can then
start with previous width zero, even when the first remaining command
is code 16. [ZeroPlans](../RCompress/Algorithms/ZeroPlans.lean) proves
both directions against the independent run grammar. Its constructive
`reserve` proof chooses legal extra values for any required total
in the interval. Reordering used for pricing does not dictate the
eventual emitted command order.

At most 318 widths occur in the whole header. Four or more long
commands imply N ≥ 44 and c > 0. Three long commands alone can
cover every such N through 318 and cost no more. Thus every optimum
is matched by one with k in {0,1,2,3}. The argument uses nonnegative
costs and the RFC count bounds. A larger input domain would need a
different cap.

For each k store the least possible short cost over its allowed
remainder interval. A missing value rules out that k. When zero lies
in the interval the short cost is zero. The price for a particular c
is the minimum of

```text
short[k] + k · (c+7)
```

over present k, disallowing positive k at c = 0. These lines give a
small lower envelope. [ZeroInterval](../RCompress/Algorithms/ZeroInterval.lean)
and [ZeroPrices](../RCompress/Algorithms/ZeroPrices.lean) prove
attainment, completeness and equality of the optional price with the
original homogeneous solver.

## Implementation handoff

1. For each price of symbol 16, prepare an 8 × 8 grid keyed by the
   prices of 17 and 0. The price of 18 is excluded from the key.
2. For each grid entry build a single [residual table](../RCompress/Algorithms/ZeroCache.lean)
   up to the largest zero run. Disable 18 before generating candidates.
   No remaining command covers more than ten entries. Query this
   table for every shorter interval. Only k = 0 needs the special
   first-command step. Cache at most four (k,cost) pairs per run.
3. Visit the [same mandatory price tuples](../RCompress/Algorithms/ZeroGrid.lean)
   in exactly the original order. When the positive capacity entry
   exists, query the grid and combine its result with the original
   positive cost.
4. Run the existing exact encoder on the winning fields only. The
   [whole-header theorem](../RCompress/Formats/Deflate/ZeroHeader.lean)
   proves equality of the ordered list of feasible choices and the
   winning proposal. The raw trained-block bytes are identical.
   This is stronger than equality of the minimum length.

**Short-run exception.** If every zero run has at most two widths,
a repeat cannot occur. [ZeroTiny](../RCompress/Algorithms/ZeroTiny.lean)
proves that an empty group costs zero. A nonempty group is impossible
at direct price zero, and otherwise costs the total number of zeros
times the direct price. The integrated solver handles this case
without allocating the grid.

## Work and storage

Let Z be the total zero count, M the maximum zero run, R the number
of such runs, and H the number of mandatory assignments that survive
the capacity test. There are at most 512 residual tables and H ≤ 4,096.
[ZeroGrid](../RCompress/Cost/ZeroGrid.lean) proves

* At most 13M + 9R generated short candidates per table.
* At most 2Z interval reads per table after the first-command work.
  Only runs longer than 138 need interval reads for a positive k.
* At most four stored price terms per run and grid entry.
  One grid has 64 entries. The 8 possible symbol-16 prices can be
  processed sequentially.
* The sum of these short-candidate, interval and evaluation counts is
  at most 9,117,696 on legal inputs. It excludes positive groups, the
  129-cell capacity recurrence and final reconstruction.

[Zero.csv](Data/Zero.csv) preserves both the unconditional grid and
the decision to use the isolated-run shortcut. The counter evaluates
the full grid even when the integrated encoder skips it. At one unit
per candidate, interval read and term, the first frontier compares
that sum with direct zero-run candidate counts and additional cached
storage. This is an intentionally narrow accounting model. A suffix
query, a command and an arithmetic check need not cost equal time.

On alice29.txt the count falls from 34,618,356 to 947,259 with a peak
of 1,159 retained terms. On an empty input, direct zero work is
98,093,868 choices. The grid uses 1,679,360 generated choices,
65,536 interval reads and 17,862 term evaluations. The earlier
whole-header trial count also included 64 positive-run candidates.

The grid increases the count for kennedy.xls from 3,636 to 4,173
and for sum from 7,320 to 7,882. Both have only isolated zeros.
The integrated formula answers 3,636 and 3,660 queries respectively
and eliminates the grid. These experiments establish no native
throughput benefit. The conditional switch was derived from the
observed loss and independently proved for the whole short-run domain.

## Qualification

`lake test` includes 33,056 direct comparisons, exhausting all four
prices at eight short lengths. Longer cases include 137–140, 275–277
and 318. The cached version reproduced the joint oracle's bytes
on six small vectors and all 11 corpus members. Both decoders accepted
them. The integrated short-run path reproduced all corpus bytes.

After the [joint study setup](JointHeader.md), run from the repository
root.

```bash
set -euo pipefail
lake build
lake test
lake exe ZeroStudy
.lake/build/bin/ZeroStudy .research-cache/corpus/*.bin > .research-cache/zero-both.csv
cmp .research-cache/zero-both.csv Research/Data/Zero.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  "$v" header curves 16 < "$f" > "$f.tinyHeader16.raw"
  cmp "$f.tinyHeader16.raw" "$f.joint16.raw"
  "$v" inflate 1100000 < "$f.tinyHeader16.raw" | cmp - "$f"
  { head -c 10 "$f.index.gz"; cat "$f.tinyHeader16.raw"; tail -c 8 "$f.index.gz"; } |
    gzip -dc | cmp - "$f"
done
```
