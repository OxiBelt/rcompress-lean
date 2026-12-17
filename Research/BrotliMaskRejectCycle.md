# Fourteen reads per nine-byte rejection cycle

[RejectionCycle](../RCompress/Formats/Brotli/Snapshots/RejectionCycle.lean) composes the stable final-edge transition nine times. Starting at fresh counters it returns to the same state and charges fourteen reads. A suffix of length at least three keeps transitions stable. The three smaller suffixes are checked separately. Decompose n as 9q+r and add 14q to entry r of the list 0,0,2,4,6,8,9,10,12.

This gives 48 reads on all oversized ranks for 31 bytes, compared with the 60-read maximum for arbitrary attempts. The invalid path returns no pair. Explicit range validation at the start may still be attractive when rejection latency matters, at the cost of an additional check on every valid request.

[MJCycleStudy](../Experiments/MJCycleStudy.lean) compares the cycle and residual formula with the exact recurrence in [MJCycle](Data/MJCycle.csv). Through 128 bytes it additionally executes the actual unranker at and above the boundary. Reproduce with `lake exe MaskCostStudy MJCycle | cmp - Research/Data/MJCycle.csv`.
