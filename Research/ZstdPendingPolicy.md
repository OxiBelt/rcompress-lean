# A cutoff frontier for each parser workload

## Separate setup from the probes

The [decoder-first schedule](ZstdPendingSchedule.md) checks
decoder dominance and the ledger guards before opening a
merge. Count one setup per residual pair that takes the merged
path. Use the number of actual price comparisons as the other
coordinate. The same short-circuit decisions are taken across
all cutoffs, so one trace per workload suffices.

[PendingPolicy](../RCompress/Formats/Zstd/Joint/PendingPolicy.lean) keeps three counters per horizon. The number of probes
at cutoff 73 already includes mandatory merges at 73 and above.
The count at cutoff zero uses all available merges. The third
counter gives the number of eligible pairs. `summarizes`
derives each intermediate cutoff's probe count from those two
extremes. `optimal` applies the certified preorder algorithm
to 74 cutoffs. The capped policy space is covered even for
unbounded cutoff inputs. Equal prices need only one representative.

## Price sets

[ZPolicyStudy](../ZPolicyStudy.lean) compares the resulting sets with pairwise elimination
on cutoffs zero through 89. It keeps 246 efficient points over
twelve source and issue-width pairs. On 89 bytes and width
eight, 44 points range from 13,552 probes and 77 merges to
8,503 probes and 397 merges. On 24 equal bytes at width four,
the extremes are 1,801 and zero versus 1,792 and twelve.
Reproduce [ZPolicy](Data/ZPolicy.csv) with `lake exe ZPolicyStudy | cmp - Research/Data/ZPolicy.csv`. Keep these traces separate.

The straightforward oracle uses at most 74×73 ordered tests,
each recomputing two linear sums over the buckets. A future
selector can suffix-sum the probe savings and setup counts.
The counts omit indexing allocation, cost of tracing and any
memory effects. A constant setup tariff is a modeling choice,
so the Pareto outputs remain the primary result.
