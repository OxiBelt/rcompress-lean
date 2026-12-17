# A safe range for the optimizer cells

[RewardBound](../RCompress/Formats/Brotli/Snapshots/Order/RewardBound.lean) uses the solved cell's permutation property to bound every position in its witness. A list of valid labels has a key below 2ⁿ. The score is a sum of at most n admissible values. The empty cell uses zero as its placeholder label. These facts give the two required inequalities without relying on modular arithmetic for correctness.

The stated range is a sufficient general condition. A specific objective with larger individual weights can still have a smaller total, but would require a separate proof. The checked narrow representation should only be used when the relevant premises are available.

[MMBoundStudy](../Experiments/MMBoundStudy.lean) exercises four constant rewards through the maximum admitted value. This family also attains the product bound for the full cell. The distance to overflow is recorded in [MMBound](Data/MMBound.csv). Reproduce with `lake exe OrderLinksStudy MMBound | cmp - Research/Data/MMBound.csv`.
