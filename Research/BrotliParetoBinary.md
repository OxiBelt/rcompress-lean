# Reduce a family to two candidate policies

[BinarySetup](../RCompress/Formats/Shared/Search/Trade/BinarySetup.lean) keeps all scans in the closed branch and all projections in the paid branch. The conditional dominance theorem rules out a better mixed assignment. The method handles the empty group and the zero-cost case with ties.

The raw count 3^N in [MACut](Data/MACut.csv) from [MACutStudy](../Experiments/MACutStudy.lean) is the number of assignments represented by the general expression. For the large cases the check compares the two incremental solvers, avoiding an impossible materialization of that count. Reproduce with `lake exe BrotliLimitsStudy MACut | cmp - Research/Data/MACut.csv`.
