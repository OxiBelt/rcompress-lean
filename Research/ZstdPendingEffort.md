# A probe bound against early-exiting scans

## A pointwise comparison theorem

Measure the number of calls comparing two resolved prices,
including the first failing one. Both policies stop immediately
on a status mismatch. The [merged version](ZstdPendingMerge.md)
may also stop via the [proven guards](ZstdPendingGuard.md).
A configurable cutoff k permits the direct scan below min(k,73).

[PendingEffort](../RCompress/Formats/Zstd/Joint/PendingEffort.lean) proves `bound` for every ledger pair, horizon and cutoff.
For a complete direct scan, strict increase and membership in
[0,i] give at most i+1 visits. Otherwise the scan has a failed
point p and charged p+1 visits. Its covering endpoint q ≤ p
has the same comparison by cancellation. A strictly increasing
list containing a failed q can visit at most q+1 points before
stopping, even with gaps. This proof counts visits without
requiring the two scans to discover exactly the same reason
for rejection.

## Costs outside the bound

[ZEffortStudy](../ZEffortStudy.lean) covers four cutoffs, ten horizons and a hundred ordered
pairs, including [the 36-visit regression](ZstdPendingHybrid.md).
At horizon 2,048 the direct cost is 74,852 visits and the
unsorted hybrid takes 1,231, losing individually five times.
The merged policy uses 550 visits with 51 strict savings.
Reproduce [ZEffort](Data/ZEffort.csv) with `lake exe ZEffortStudy | cmp - Research/Data/ZEffort.csv`.

Extra status checks, producing the two streams and comparing
their heads are real costs outside this theorem. A future
caller can vary the cutoff by workload with exactly the same
decision and worst-case guarantee. The development does not
derive a cycle-optimal cutoff.
