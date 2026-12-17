# Dense rows with a six-byte access limit

[StoredPair](../RCompress/Formats/Brotli/Snapshots/StoredPair.lean) packs the integer ranks at the width of the largest actual value in each row. A row of N entries and stride w costs ceil(Nw/8) bytes. The direct extractor reads only bytes intersecting the field. It returns the integer at index i when i is in range. An explicit row count handles zero-width fields.

At widths through 41, the largest initial bit offset of seven still fits a six-byte span. For stride 42 the offset is always even because each field starts at 42i bits from a byte boundary. Offset six yields exactly 48 covered bits. Starting at offset seven would instead touch seven bytes. Keep the alignment assumption when concatenating rows.

[MJFullStudy](../Experiments/MJFullStudy.lean) checks both the row end and every entry in [MJFull](Data/MJFull.csv). The built-in stride reduction saves 2,784 bytes against the universal per-length stride projection. Add 2,976 logical bytes for the shared weights and account separately for descriptors, temporary storage and the cost of unranking. Reproduce with `lake exe MaskCostStudy MJFull | cmp - Research/Data/MJFull.csv`.
