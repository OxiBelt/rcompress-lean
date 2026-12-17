# Interior bits count the skipped choices

[EfficientCount](../RCompress/Algorithms/Reservation/EfficientCount.lean) partitions the indices other than the last into clear and set bits of n = v+1. The retained set consists of the clear ones and the final index. This supplies a nonnegative identity before any subtraction. The last rank exists whenever v > 0.

[NVCountStudy](../Experiments/NVCountStudy.lean) records the full size ranges and 1,048,576 retained choices in [NVCount](Data/NVCount.csv). Each instance keeps its own frontier. Reproduce with `lake exe GrowthShiftStudy NVCount | cmp - Research/Data/NVCount.csv`.
