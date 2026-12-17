# Charging ordinary writes and replacements together

[BatchSaving](../RCompress/Algorithms/Reservation/BatchSaving.lean) charges the incoming length for stable capacity and the full destination size for growth. A stable zero-capacity put is counted as a request even though it cannot change a byte. At unchanged capacity the peak is the held size. Growth charges simultaneous old and new slots. These counts exclude any caller-owned packet, allocator rounding and temporary implementation buffers.

[NXSpaceStudy](../Experiments/NXSpaceStudy.lean) compares separate and joined requests at selected lengths in [NXSpace](Data/NXSpace.csv). This is a matched comparison of logical operations. Merging packets can increase buffering delay and require more private output storage even when all ring counts improve. Reproduce with `lake exe GrowthTransferStudy NXSpace | cmp - Research/Data/NXSpace.csv`.
