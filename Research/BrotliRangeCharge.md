# Reconstructing the screening price from one mask level

[CachedWidths](../RCompress/Formats/Brotli/Snapshots/Order/CachedWidths.lean) folds a mask query over prior page indices. Each returned mask is charged by the bit width of its cardinality. The final page uses its own mask and its actual length, computed from the row length minus the prior capacity with a cap at page size. The empty sentinel is priced consistently as well.

A cached estimate still assumes that the allowed prefix for each page can be chosen independently. This is a relaxation. Its equality with the direct estimator permits changing the data access pattern independently of the decision rule.

[MRShortStudy](../Experiments/MRShortStudy.lean) compares the points, rounded estimates and an original-order upper bound through 1,025 positions. See [MRShort](Data/MRShort.csv). Reproduce with `lake exe RangeRowsStudy MRShort | cmp - Research/Data/MRShort.csv`.
