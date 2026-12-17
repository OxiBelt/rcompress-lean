# Exact additions by transposing the bit incidence matrix

[AdditionCount](../RCompress/Formats/Brotli/Snapshots/Order/AdditionCount.lean) counts the set bits for each bit column over every mask. Interchanging the two finite sums turns this into the sum of subset cardinalities. The previously proved order-graph count now applies, including at n = 0. An update counts even if it adds zero.

The resident code inspects n times 2^n bits and writes half as many destinations. Histogram setup, source reads, array operations and the common optimizer remain outside this addition count. The equality with predecessor count alone does not imply that both computations can share a single traversal. The transform needs a previous bit layer, while the optimizer needs completed scores of smaller masks.

[MOSumStudy](../Experiments/MOSumStudy.lean) checks each column, both sum orders and the first strictly better page count when only additions and direct comparisons are charged. A zero threshold in [MOSum](Data/MOSum.csv) marks no active queries. Reproduce with `lake exe ZetaSetupStudy MOSum | cmp - Research/Data/MOSum.csv`.
