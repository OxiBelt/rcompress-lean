# An abstract binary network for constraint intersection

[TileReduction](../RCompress/Formats/Brotli/Scalars/TileReduction.lean) permits empty nodes and charges a unit for each binary meet. A leaf is an already computed constraint. Parallel depth is the number of joins along the longest path. The proof uses addition for leaf counts, maximum for concurrent depths and the composition law for the merge.

The model omits group detection, per-leaf computation, register shuffling, idle lanes and divergence. A deliberately skewed tree provides a control for unnecessary dependencies.

[LTProductStudy](../LTProductStudy.lean) records the checks in [LTProduct](Data/LTProduct.csv). Reproduce with `lake exe LTProductStudy | cmp - Research/Data/LTProduct.csv`.
