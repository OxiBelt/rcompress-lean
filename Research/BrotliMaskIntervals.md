# Reversible child intervals

[Intervals](../RCompress/Formats/Brotli/Snapshots/Intervals.lean) uses one ordered list of successors and one nonnegative weight per successor. Place branches consecutively in list order. Compute the lower endpoint by summing preceding weights. To locate an absolute rank, subtract widths until the remainder is smaller than the current width. Each successful residual falls in its chosen half-open interval.

Zero weights produce empty intervals. They are valid for the partition algorithm even though the actual language has positive counts. The position theorem requires unique keys. Without that premise a repeated key could designate a later interval while the lower-endpoint routine stops at its first occurrence.

[MJGapStudy](../Experiments/MJGapStudy.lean) generates every width vector with entries from zero to three, expands the child-index pairs directly and compares both operations to that expansion in [MJGap](Data/MJGap.csv). A decoder needs at most five branch tests for the original mask alphabet. Reproduce with `lake exe MaskRankStudy MJGap | cmp - Research/Data/MJGap.csv`.
