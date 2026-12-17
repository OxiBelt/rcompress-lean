# Exact storage when every page is full

[AlignedPages](../RCompress/Formats/Brotli/Snapshots/Order/AlignedPages.lean) derives fullness from the page-count rule and divisibility. No extra live tail is present, and mapping to new indices preserves the shape of every segment. The per-page rounding expression simplifies to u times that page's field width. Summing gives the width objective times u.

The directory cost is a separate monotone function of the same sum. This gives a true byte optimum at a fixed full page size. It covers the empty row. The earlier counterexample shows why retaining the divisibility hypothesis is necessary for this inference.

[MNFlatStudy](../Experiments/MNFlatStudy.lean) builds actual endpoint arrays and compares their measured sizes with all direct permutations on four page sizes, five block counts and six alphabet sizes. The totals in [MNFlat](Data/MNFlat.csv) retain the minimum, maximum and original layout. Reproduce with `lake exe OrderPhysicalStudy MNFlat | cmp - Research/Data/MNFlat.csv`.
