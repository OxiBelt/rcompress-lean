# A mergeable summary for bounded edit queries

Suppose every request for the value of the
[optional edit allocation](EditThreshold.md) has a
known upper bound C. A worker receives an arbitrary
subset of the boundaries and must summarize it before
the exact budget k ≤ C is known. The earlier six exact
frequencies grow with the input. Here each counter
is bounded by the **query budget alone**.

## Six cumulative counts

For thresholds t = 1, 2, 4, 7, 8, 9 let c(t) be
the number of benefits at least t, clipped to C.
For k at most C set y(t) = min(k,c(t)). The exact
maximum saving is

    y(1) + y(2) + 2 y(4) + 3 y(7) + y(8) + y(9).

Picture the k highest gains as integer heights. Each
height contributes once per occupied level. No gain
equals 3, 5 or 6. Levels three and four have the same
occupancy, as do five through seven.
[GainLayers](../RCompress/Algorithms/GainLayers.lean)
verifies this calculation against the independently
proved maximum, including C = 0 and zero gains.

Merge two summaries by componentwise addition capped
at C. `merged` proves equality with summarizing the
concatenation. Any binary grouping works. A permutation
of the workers does not affect the count results.
Selecting exact positions still requires an order for
the tie policy. Use the same C across workers or
explicitly lower the common ceiling before combining.

## Necessity and early termination

[GainSlope](../RCompress/Cost/GainSlope.lean)
proves that for any integer t ≥ 0 the increase from
budget j to j+1 is strictly larger than t precisely
when more than j gains exceed t. The argument uses
the optimal threshold and dual upper bounds on either
side of the step. Therefore the values from zero
through C determine every capped count. The theorem
`sufficient` proves that two lists have equal summaries
if and only if all permitted price queries agree.

[Saturated](../RCompress/Algorithms/Saturated.lean)
gives a direct scan. At a nine-byte gain, for instance,
increment every unsaturated count. Stop as soon as
the count for nine reaches C. No extension can improve
any permitted query at this point. Conversely, when
this condition fails, a suitable suffix can change
a query. The proof uses one further nine as the
distinguishing extension. This is a stopping rule for
benefit values only. An input verifier must still
process its entire source. The base edit requirements,
initial transfer costs and budgets not covered by
C remain external to this statistic.

[LayerSupport](../RCompress/Cost/LayerSupport.lean)
proves the converse construction. Every nonincreasing
six-tuple of naturals in 0…C is attained by a sequence
of length at most C. Take successive count differences
as exact frequencies in the six bins. Consequently
distinct legal six-tuples must give different answers
somewhere in the allowed range.

## Experiments and handoff

The [exhaustive check](Data/LayerCheck.csv) tests every
list of length zero through five over all seven gains,
at ceilings zero through five. It compares formulas to
the sublist-optimal selector, checks uniqueness of the
summary given a curve, reconstructs attainable lists,
and tries every binary split in both merge orders.
There were 411768 queries and 686286 split tests.

| C | Distinct price curves |
|---:|---:|
| 0 | 1 |
| 1 | 7 |
| 2 | 28 |
| 3 | 84 |
| 4 | 210 |
| 5 | 462 |

[Stopping examples](Data/LayerValues.csv) use the full
padding table and two constructed orders. With 128
nines, the first k entries suffice for k ≤ 128.
With 128 eights followed by sixteen nines, the answer
at budget 16 stabilizes at the last entry under the
extension criterion. The 255 padding cases contain
just two nines, so that test alone cannot terminate
earlier for larger caps. NA in the table records that
the stopping condition was never met, even if no
later actual benefit would improve the answer.

```bash
set -eo pipefail
lake build LayerStudy
lake exe LayerStudy --oracle | cmp - Research/Data/LayerCheck.csv
lake exe LayerStudy | cmp - Research/Data/LayerValues.csv
```

Use `Marginal.pack C` on disjoint partitions,
`Layers.merge C` to reduce them and `Layers.query` to
answer. With a fixed six-element alphabet the scan
costs O(n), a merge and query take constant work in
the counter model, and the largest price is 9C.
Saturating counters can still overflow if addition
wraps before the minimum. Check remaining capacity or
use a wider intermediate. The scan can update up to
six counters per gain versus one counter in the
uncapped histogram. Compare the extra updates to the
benefit of smaller counters, early exit and merging.
A reduced logical range does not guarantee smaller
physical storage or native speedup.
