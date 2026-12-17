# A combined optimum over compatible sizes

[AlignedMenu](../RCompress/Formats/Brotli/Snapshots/Order/AlignedMenu.lean) evaluates the unpaged row once and solves the smaller compatible page sizes. A complete candidate carries a period and a physical mask table. Choose the least retained byte count. The proof treats a single oversized page by comparison with the unpaged candidate, and other periods by the exact subset theorem.

The coverage proof for the whole menu assumes a bounded alphabet, bounded row length and the stated divisibility or single-page condition. On an incompatible row the selector can still return an exact lookup. It may omit useful partially filled competitors. Its optimization scope must remain explicit.

[MNSizesStudy](../Experiments/MNSizesStudy.lean) crosses five size options with every ordering through six symbols. It compares materialized payloads and checks the winning array at all source positions in [MNSizes](Data/MNSizes.csv). Reproduce with `lake exe OrderPhysicalStudy MNSizes | cmp - Research/Data/MNSizes.csv`.
