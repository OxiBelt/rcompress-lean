# Bound the work of direct subset merging

A state of size k has k predecessors. Each predecessor has
k−1 keys and by the [rank cap](LZProbeRankRecursion.md)
at most k efficient answers. Thus the incoming list has at
most k² elements. Apply the original short-circuit comparison
bound and sum over the 2^n addresses. The retention bound
sums one plus subset size over the same addresses.

[ProbeOperations](../RCompress/Algorithms/Waves/ProbeOperations.lean) proves these counts for the candidate lists used by each
nonempty cell. The empty cell initializes one entry. [JDirectCostStudy](../JDirectCostStudy.lean)
reconstructs the proposed lists from the completed grid and checks
the exact pruning results. Reproduce [JDirectCost](Data/JDirectCost.csv) with `lake exe JDirectCostStudy | cmp - Research/Data/JDirectCost.csv`.

These bounds omit set decoding, filtering the workload, allocating
candidate lists and representing each retained order. In the Lean
reference, testing pending samples with membership in a list can
require a full key scan for each coordinate. The proved comparison
bound applies only to preference tests.
