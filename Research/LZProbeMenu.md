# Synthesize from one occupancy test and all scan orders

Use the [two-form theorem](LZProbeNormal.md) to replace any
competitor by a member of the menu. Inclusion of the observed
keys controls both components of the workload score. No assumptions
about independence between samples or their frequencies are needed
for that transfer. Global exactness of every tree still uses the
entire Boolean domain.

[ProbeMenu](../RCompress/Algorithms/Waves/ProbeMenu.lean) constructs a list of the occupancy strategy and one scan for
each permutation. Each selected tree carries its score. Pruning
keeps a valid witness for every efficient point and preserves
incomparability. The cardinality counts distinct descriptions,
which may agree on all outputs or on all sampled costs.

[JCoverMenuStudy](../JCoverMenuStudy.lean) checks the universal peak against the selected candidates.
With six edges, H = 7 and A = 1 the uniform cube yields (6,120)
and (7,8). Reproduce [JCoverMenu](Data/JCoverMenu.csv) with `lake exe JCoverMenuStudy | cmp - Research/Data/JCoverMenu.csv`. The sum at the lower peak
need not be small on that distribution.
