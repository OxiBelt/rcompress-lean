# Enumerate reachability with a characteristic bitset

[ReachSets](../RCompress/Formats/Brotli/Segmentation/ReachSets.lean) gathers destination bits by Boolean union, starting at a single seed. The solver traverses only input codes below the declared bound. Its completeness proof therefore explicitly requires valid reachable paths to remain in that domain. Repeated paths to the same destination require no multiplicity.

The direct implementation scans the state domain and visits every possible outgoing request of each live state. It retains one bit per possible code. These are logical bitset operations on Lean naturals, whose primitive cost grows with the word width.

[MBSeenStudy](../Experiments/MBSeenStudy.lean) records the checks in [MBSeen](Data/MBSeen.csv). Reproduce with `lake exe BrotliCountersStudy MBSeen | cmp - Research/Data/MBSeen.csv`.
