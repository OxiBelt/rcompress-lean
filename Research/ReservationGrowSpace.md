# Bound live ring cells and schedule metadata

[GrowingStorage](../RCompress/Algorithms/Reservation/GrowingStorage.lean) bounds used cells by the smaller of the requested horizon and delivered count. Before retirement a live bank attains that occupancy. Its cell count is at most twice occupancy and never exceeds the capped horizon. The remaining queue length is at most floor(log2(capped horizon)) plus two, using Lean's zero convention. Delivered count plus pending output length is at most the global output budget.

The controller records an upper envelope for serial replacement, even if batching coalesces allocations. This is distinct from actual slot materialization. The memory result excludes entropy tables, immutable dictionaries, user-owned output, queued input bits and implementation overhead.

[OASpaceStudy](../Experiments/OASpaceStudy.lean) measures both pending bytes and retained history in [OASpace](Data/OASpace.csv). A 131,071-byte cut already distinguishes the policies. Powers of two held 131,072 cells at peak while the other two schedules held 262,128. Terminal optimality for a prescribed horizon need not minimize capacity at a particular cut. Reproduce with `lake exe GrowingStreamStudy OASpace | cmp - Research/Data/OASpace.csv`.
