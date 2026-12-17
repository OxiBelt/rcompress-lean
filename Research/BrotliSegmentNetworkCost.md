# Exact work and stage counts for the prefix network

[PrefixBudget](../RCompress/Formats/Brotli/Segmentation/PrefixBudget.lean) charges one stage for every level with any live composition and one for every level with any digit reads. The recursion replaces n by ceiling(n/2). The resulting residual for n−1 halves by integer division, giving the binary population correction.

The schedule assumes enough independent lanes and unit latency for each kind of stage. It excludes table generation, gather, shuffles and lane utilization. The exact counts are for this schedule, with no assertion of a universal minimum-depth prefix network.

[MDStatsStudy](../Experiments/MDStatsStudy.lean) records the checks in [MDStats](Data/MDStats.csv). Reproduce with `lake exe BrotliLanesStudy MDStats | cmp - Research/Data/MDStats.csv`.
