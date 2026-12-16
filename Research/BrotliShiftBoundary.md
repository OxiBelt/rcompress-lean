# Reusing a segmentation across candidate parameters

[StablePartition](../RCompress/Formats/Brotli/Scalars/StablePartition.lean) uses the unchanged extent and leading class of each unit. Rewriting only the first group leaves the remaining partition untouched. Applying the operation everywhere preserves the full sequence of lengths.

This permits a single start mask per input word for repeated evaluations of the same mode or different shift modes. Charge a scan and mask storage up front. The result does not establish a benefit for one attempted transform.

[LSStableStudy](../LSStableStudy.lean) records the checks in [LSStable](Data/LSStable.csv). Reproduce with `lake exe LSStableStudy | cmp - Research/Data/LSStable.csv`.
