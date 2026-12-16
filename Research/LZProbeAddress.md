# Order dependencies by clearing one bit

Use one bit per fee key. Address zero is the empty set and the
low n bits all set give the full set. For an edge i already in
the subset, toggling bit i clears it. [ProbeAddress](../RCompress/Algorithms/Waves/ProbeAddress.lean) checks bit membership,
proves the child differs at that bit and is contained in the
parent mask, and derives strict numeric decrease. Clearing a bit
without proving it present could instead create a forward reference.

[JBinaryIndexStudy](../JBinaryIndexStudy.lean) checks the backward ordering and the actual erased list
for every transition over fourteen address widths. Reproduce
[JBinaryIndex](Data/JBinaryIndex.csv) with `lake exe JBinaryIndexStudy | cmp - Research/Data/JBinaryIndex.csv`. At width thirteen a dependency can be 4,096
entries earlier. Numeric adjacency is not a guarantee of a small
working set.

Use bit numbering consistent with the fee vector, and handle an
empty dimension separately before shifting at a native word limit.
This is an offline algorithm for bounded groups.
