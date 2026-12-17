# The minimum sum of widths over every label order

[WidthSum](../RCompress/Formats/Brotli/Snapshots/Order/WidthSum.lean) adds the page-by-page conservation equations. The right-hand side depends on the alphabet size and number of pages, and is invariant under a shared permutation. This gives the objective used by the previously verified subset optimizer. The result quantifies over all legal permutations, including those outside the three-order heuristic menu.

A duplicate page contributes separately and can alter the optimum. Duplicated values inside the same page affect its support only once. The aim is the sum of per-page field widths, which also determines the cumulative directory width. Full byte optimality needs an additional argument about how many entries each page holds.

[MNPageStudy](../Experiments/MNPageStudy.lean) prices each actual candidate by the narrow width of each page after mapping labels. It retains extrema and the original order for every profile in [MNPage](Data/MNPage.csv). Reproduce with `lake exe OrderPagesStudy MNPage | cmp - Research/Data/MNPage.csv`.
