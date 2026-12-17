# Exact coverage with no empty pages

[SliceBudget](../RCompress/Formats/Brotli/Snapshots/Pages/SliceBudget.lean) first proves that concatenating the first K extracted slices gives the first pK labels. This is a prefix property independent of whether the final page exists or is full. The page count derived from the last index is the smallest integer K covering the input, so no empty page is emitted.

These are properties of the fixed-period design. They do not establish that equal-size pages are best among variable partitions. The equal-period assumption pays for simple direct indexing. Each slice inherits the original value bound, which allows per-page width computation.

[MLTotalStudy](../Experiments/MLTotalStudy.lean) tests exact multiples, near-boundary sizes and the maximum modeled custom word-row population at eleven page sizes in [MLTotal](Data/MLTotal.csv). A predecessor page count cannot cover a nonempty row. Reproduce with `lake exe LabelPagesStudy MLTotal | cmp - Research/Data/MLTotal.csv`.
