# When a page fits in d bits

[RankPrefix](../RCompress/Formats/Brotli/Snapshots/Order/RankPrefix.lean) starts with the proposed order of original mask IDs. Replace each page element with its first index in the order. The narrow-vector theorem characterizes a fitting width by an upper bound on every assigned rank. For an existing element in a duplicate-free order, a rank strictly below K is equivalent to membership in the prefix of length K. This proves the coverage criterion even with repeated labels inside a page.

The premise that the order covers the original values is essential. Searching for an absent label would return a position past the table. Always check the remapping or generate the order from a proved permutation.

[MNPrefixStudy](../Experiments/MNPrefixStudy.lean) duplicates and reverses each membership pattern before ranking to test that repetitions do not affect the threshold. It compares direct positional inclusion with actual widths in [MNPrefix](Data/MNPrefix.csv). Reproduce with `lake exe OrderPagesStudy MNPrefix | cmp - Research/Data/MNPrefix.csv`.
