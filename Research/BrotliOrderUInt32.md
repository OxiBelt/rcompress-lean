# A packed 32-bit subset cell

[LinkTable](../RCompress/Formats/Brotli/Snapshots/Order/LinkTable.lean) packs a label plus sixteen times the score. Both bounds are available before conversion to UInt32. Remainder and quotient recover the two components. The generic representation theorem then covers the whole dynamic program and the selected order.

There are two distinct failure modes outside this contract. A score of 2²⁸ wraps the packed word to zero with label zero. A label of sixteen carries into the next score. Both are kernel-checked counterexamples. The logical four-byte entry bound excludes the array header, transient labels, range enumeration and page-price data.

[MMCompactStudy](../Experiments/MMCompactStudy.lean) compares the stored link at every cell to the direct unbounded representation. It records reconstructed orders and prices for constant and varying rewards in [MMCompact](Data/MMCompact.csv). Reproduce with `lake exe OrderLinksStudy MMCompact | cmp - Research/Data/MMCompact.csv`.
