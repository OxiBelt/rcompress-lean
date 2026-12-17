# The active threshold of a subset

[PrefixVolume](../RCompress/Formats/Brotli/Snapshots/Order/PrefixVolume.lean) filters the label range using the prefix mask. Because every prefix of a permutation is duplicate-free, the selected set has exactly the prefix length. It is therefore possible to recognize the next width threshold from the set alone. A bitwise subset check then decides whether a page has already been covered.

For an alphabet of U distinct values, the relevant prefix sizes are powers of two strictly smaller than U. The full set covers every page and supplies no additional bit of saving. An empty or one-symbol alphabet therefore has no active threshold.

[MNLevelStudy](../Experiments/MNLevelStudy.lean) rotates the rank order and checks all relevant cardinalities, including shortened and non-power-of-two alphabets. The membership checks are reported in [MNLevel](Data/MNLevel.csv). Reproduce with `lake exe OrderPagesStudy MNLevel | cmp - Research/Data/MNLevel.csv`.
