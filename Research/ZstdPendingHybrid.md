# Adaptive comparison can lose on early exit

## A safe worst case can hide an expensive rejection

After the [constant tests](ZstdPendingGuard.md), scan directly
through prefix 72. Above that, use the [endpoint index](ZstdPendingIndex.md).
[PendingHybrid](../RCompress/Formats/Zstd/Joint/PendingHybrid.lean) derives the decision and a min(i+1,73) upper bound on
the number of price comparisons, including a failed comparison.
Filtering and indexing up to 73 slots have additional cost.

Consider a nonfinal count of 65,535, successor literal class
zero and match class one. Compare against a final count zero
and both classes zero, with 23 more committed bits. At prefix
zero the delayed fee and both class penalties exactly fit.
At one, the new extra field needs one more bit. The index
visits the origin and 34 saturated shifts before reaching
one. `repeated` proves the 36 visits with a horizon of 73.
The direct scan stops after two. This example uses ledger
inputs under a universal comparator contract.

## Reproduction

[ZHybridStudy](../ZHybridStudy.lean) checks the decision and visit bound in 60 cases.
See the discontinuity from 72 to 73 in case zero in [ZHybrid](Data/ZHybrid.csv).
Reproduce with `lake exe ZHybridStudy | cmp - Research/Data/ZHybrid.csv`. A cutoff alone does not eliminate this
failure mode. A future implementation should arrange probes
in strictly increasing order to avoid spending work on
duplicates or later intervals before a failing one.
