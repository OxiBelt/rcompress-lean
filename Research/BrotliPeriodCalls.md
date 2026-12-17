# Bounded solver calls after pruning

[SweepBound](../RCompress/Formats/Brotli/Snapshots/Order/SweepBound.lean) proves the cost invariant for every reachable counter state. One subtlety is that a paid trial can return an equal or higher price. Charging only strict improvements would therefore underestimate work. The bound uses solved entries. The rejected count is exact, so it also yields a bound in terms of menu size and measured rejections.

The experiment verifies each prefix by tracking price decreases independently. The sampled calls are below the maximum because many rows are full or have no attainable interior improvement. There is no distribution-independent guarantee that a specified fraction of candidate periods can be rejected.

[MQCountStudy](../Experiments/MQCountStudy.lean) records 54 scans and 1,110 menu visits. See [MQCount](Data/MQCount.csv). Reproduce with `lake exe ScreenTotalsStudy MQCount | cmp - Research/Data/MQCount.csv`.
