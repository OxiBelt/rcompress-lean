# Exact support over overlapping fragments

[OverlapKeys](../RCompress/Formats/Brotli/Snapshots/Order/OverlapKeys.lean) applies the overlapping-range principle of [sparse tables](https://cp-algorithms.com/data_structures/sparse-table.html) to ordinal sets. For related range-minimum preprocessing see [Erickson's notes](https://jeffe.cs.illinois.edu/teaching/datastructures/notes/01-RMQ-LCA.pdf). The operation here is bitwise OR. Its idempotence ensures duplicate labels and overlap never inflate the support. The subsequent increasing-period sweep will keep one level at a time.

The proof decomposes the first interval at the offset. The overlapping suffix has support contained in the second interval, even if the row is already exhausted. This justifies union by natural-number masks before narrowing. A count of occurrences cannot use the same shortcut.

[MRJoinStudy](../Experiments/MRJoinStudy.lean) includes 112,640 overlapping and 74,410 truncated cases, with overlap between the two categories. [MRJoin](Data/MRJoin.csv) retains negative tests using exclusive OR and integer addition. Reproduce with `lake exe RangeMasksStudy MRJoin | cmp - Research/Data/MRJoin.csv`.
