# A single reward for crossing a width threshold

[SingleThreshold](../RCompress/Formats/Brotli/Snapshots/Order/SingleThreshold.lean) scores a candidate subset by checking both its cardinality and its coverage of one page. Along any full order there is exactly one prefix with the required size. The isolated-index identity selects it, and the rank-threshold equivalence supplies the result.

This distinction avoids paying repeatedly for one early-covered page. Rewarding every larger prefix would favor early positions even when the page's actual width had already stabilized. A page empty of labels fits every threshold, consistently with a zero-width encoding.

[MNHitStudy](../Experiments/MNHitStudy.lean) checks the reward against direct widths. A second count uses the fact that a prefix of length 2ᵈ has exactly 2 raised to that prefix length possible subsets. Both checks are recorded in [MNHit](Data/MNHit.csv). Reproduce with `lake exe OrderPagesStudy MNHit | cmp - Research/Data/MNHit.csv`.
