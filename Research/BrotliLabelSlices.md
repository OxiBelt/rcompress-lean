# Directly addressing a page and its local ordinal

[RowSlices](../RCompress/Formats/Brotli/Snapshots/Pages/RowSlices.lean) takes consecutive slices of the label array. Page j begins at p times j. Its live length is the lesser of p and the remaining labels. On a nonempty row, generate pages through the one containing the last position. Empty rows generate no directory entries.

The reference first converts the list to an array once. Each lookup can then compute its page directly, with no search by length. Merely rounding the row length up and assuming a full final block would admit extra positions. Keep the original count for rejecting misses. A zero period is excluded by the indexing proof and rejected at the byte-directory interface.

[MLBandsStudy](../Experiments/MLBandsStudy.lean) compares quotient and remainder against the original optional array reads after flattening each split in [MLBands](Data/MLBands.csv). It covers both powers of two and non-power-of-two periods. Reproduce with `lake exe LabelPagesStudy MLBands | cmp - Research/Data/MLBands.csv`.
