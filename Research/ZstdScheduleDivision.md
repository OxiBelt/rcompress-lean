# Dividing the block list into bounded nonempty batches

[StreamBoundary](../RCompress/Formats/Zstd/Templates/Schedule/StreamBoundary.lean) clips a request of zero to one, stops on an empty list and otherwise consumes a positive prefix. Strict decrease of the remaining list proves termination. At the last group fewer than H slots go unused. This gives a direct bound on the number of internal cuts without a division in the hot rendering loop.

Avoid treating an empty input chunk as the end of a batch. The number of chunks, not their byte lengths, determines the partition. A future stream producer can fill H chunk slots and carry an end indicator when the source closes.

[KQBoundedStudy](../KQBoundedStudy.lean) records the largest occupancy and number of charged cuts in [KQBounded](Data/KQBounded.csv). Reproduce with `lake exe KQBoundedStudy | cmp - Research/Data/KQBounded.csv`.
