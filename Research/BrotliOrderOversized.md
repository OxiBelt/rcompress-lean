# A single page cannot improve on an unpaged row

[SinglePageBound](../RCompress/Formats/Brotli/Snapshots/Order/SinglePageBound.lean) uses the minimum-page theorem to show that a positive-size request covering the whole input yields exactly one slice when the row is nonempty. Thus the support table and label data agree with the unpaged representation in size for the same order. A nonnegative directory term cannot improve it.

No divisibility assumption is needed for this case. Removing these candidates avoids a useless optimization pass, particularly in short dictionary rows. Choosing period zero keeps the source count and still rejects missing entries.

[MNWideStudy](../Experiments/MNWideStudy.lean) checks all orders on five symbols at lengths around typical page boundaries. Per-profile ties and the largest observed extra charge are retained in [MNWide](Data/MNWide.csv). Reproduce with `lake exe OrderPhysicalStudy MNWide | cmp - Research/Data/MNWide.csv`.
