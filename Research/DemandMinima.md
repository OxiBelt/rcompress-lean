# Building aligned minima on demand

[Continuous maintenance](RangeMinima.md) compares most new suffix
scores with a carry, even if no interval will ever read the result.
This alternative builds a minimum on its first request and reuses it
while reachable. The important question is whether the resulting
checks and fills cost less than continuous maintenance on a particular
input.

## A one-sided test without a tag

Use exactly floor(H/B)+1 cells for maximum copy length H and group
width B > 0. Each cell holds just the minimum score and its winning
absolute position. Initialize positions to N+1, one beyond the
terminal index N. For a complete aligned group starting at j, read
slot (j/B) mod cell count. A cached entry is usable precisely when

```text
winningPosition < j+B
```

On a miss compute the leftmost minimum over [j,j+B), install it and
return it. The test needs neither a separate group identifier nor a
lower-bound comparison. The backward schedule is essential.

* The empty sentinel is too large, since j+B ≤ N+1.
* Suppose an incumbent originated at r. Its winner lies between r
  and r+B−1. If r > j, disjointness of aligned groups gives r ≥ j+B.
* An incumbent with r < j would also satisfy r ≥ current suffix start.
  It was built at or after that position in index order, since the
  traversal descends. Both r and j would then be in the live horizon.
  [Distinct live starts](../RCompress/Core/Rolling.lean) cannot share
  a slot.
* This leaves r = j, in which case the test succeeds. All scores
  used to compute the minimum remain final.

[Demand](../RCompress/Core/Demand.lean) proves the test and insertion.
[Seen](../RCompress/Core/Seen.lean) proves that for every reachable
query the test agrees with previous membership. [SeenKeys](../RCompress/Core/SeenKeys.lean)
turns this into a distinct-group ledger. A miss appends exactly one
new group identifier in the mathematical accounting. No such log
is retained at run time. The number of fills is at most
floor((N+1)/B), including on a traversal with wraparound.

[DemandSweep](../RCompress/Algorithms/DemandSweep.lean),
[DemandScan](../RCompress/Algorithms/DemandScan.lean) and
[DemandTable](../RCompress/Algorithms/DemandTable.lean) thread the
bank through aligned groups, price runs, source intervals and the
complete backward table. They preserve exactly the scalar score and
chosen token at every position. [FastDeflate](../RCompress/Formats/Deflate/FastDeflate.lean)
uses either policy for the initial fixed parse and for each guided
reprice. Both produce identical complete bytes under the same policy
schedule.

## A cost guarantee and its limit

Let T be the number of scalar lengths, Q the number of complete
group requests, M the misses and R = Q−M the hits. Charge a miss
B−1 comparisons to compute the minimum and one to compare it with
the incumbent. A hit needs one score comparison. The
[accounting proof](../RCompress/Cost/DemandCost.lean) gives these
equations.

| Quantity | Count |
|---|---|
| Score comparisons | T − (B−1)R |
| Hit tests | Q |
| Suffix and group record reads | T − (B−1)R + M |
| Group stores after initialization | M |

Score comparisons never exceed those of either the scalar scan or
continuous maintenance on the same requests. Charging one additional
comparison per hit test changes the comparison threshold to
Q ≤ (B−1)R. In particular, **at width two the total is exactly T+M**.
Even perfect reuse can only tie the scalar count under that model.
The first miss costs an extra read of the old slot and a store.
Asymptotic query work remains O(T) before accounting for the hash
search. Storage is bounded independently of the file size except
for the suffix table and the bit width of individual positions and
scores.

## Experiments

[DemandStudy](../DemandStudy.lean) replays the same absolute requests
against a constant suffix vector. [DemandMeter](../RCompress/Cost/DemandMeter.lean)
proves that hit answers for identical request histories agree for
any values, and that the singles, groups and price reads match the
rolling model. The program checks the fill ceiling and score equations
on every row of its report. As in [RangeStudy](RangeMinima.md),
the fixed run table is priced as reusable and the trained one is
built once. The frontier compares score comparisons **plus** guards,
logical loads, logical stores and hit records. Price and score loads
are both included. Rolling fills count aligned stores, which can
include a final partial group.

The [Canterbury records](Data/Demand.csv) have eleven group widths
and a scalar reference for each of the fixed and first learned-price
passes. The [synthetic records](Data/DemandSynthetic.csv) include
runs, periods, changing prefixes and a sparse ramp.

| Trained pass, corpus total | Group queries | Fills | Score comparisons | With guards |
|---|---:|---:|---:|---:|
| Scalar | 0 | 0 | 50,360,044 | 50,360,044 |
| Demand 2 | 19,049,291 | 781,686 | 32,092,439 | 51,141,730 |
| Demand 4 | 8,032,467 | 133,546 | 26,663,281 | 34,695,748 |
| Demand 5 | 6,075,884 | 89,919 | 26,416,184 | 32,492,068 |
| Demand 8 | 3,218,154 | 47,898 | 28,168,252 | 31,386,406 |
| Demand 64 | 2,897 | 1,525 | 50,273,608 | 50,276,505 |

On trained plrabn12.txt, width five uses 192 fills for 2,252 queries.
Its guarded total of 1,449,386 beats the scalar 1,455,374 and the
rolling 1,831,856. At the same width on trained kennedy.xls there
are no requests. Demand ties the scalar score count and avoids
205,949 aligned stores. On the 16,384-byte trained ramp at width
four, two queries are both misses. Continuous maintenance costs
14,680 score comparisons. Demand falls to 2,397 but adds two guards,
so the scalar alternative remains cheaper. Rolling has the smallest
guard-inclusive comparison count in 20 of the 22 corpus problems.
Including stores and capacity changes the tradeoff. Of the 242
demand points, 211 remain on their corresponding frontiers.

## Reproduction and implementation notes

Use [the corpus protocol](Corpus.md) from repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe DemandStudy | cmp - Research/Data/DemandSynthetic.csv
lake exe DemandStudy .research-cache/corpus/*.bin | cmp - Research/Data/Demand.csv
v=.lake/build/bin/Vectors
for f in .research-cache/corpus/*.bin; do
  "$v" dp-fixed 16 < "$f" > "$f.dp16.raw"
  "$v" reprice best 16 < "$f" > "$f.reprice.best"
  for b in 2 5 8; do
    "$v" range demand-fixed 16 "$b" < "$f" | cmp - "$f.dp16.raw"
    "$v" range demand-mixed 16 "$b" < "$f" | cmp - "$f.reprice.best"
  done
done
```

All 66 byte comparisons passed. [Tests](../Checks/Demand.lean) compare
the one-sided test with a separate full seen-set and check complete
suffix tables and mixed streams. Preserve descending order, the
maximum horizon, alignment and the sentinel. Never reuse this bank
across passes with changed prices. A conversion to a relative or
wrapping position representation requires a fresh proof. Keep
hardware claims open until there is an independent implementation
and a workload-specific evaluation of the extra condition and loads.
