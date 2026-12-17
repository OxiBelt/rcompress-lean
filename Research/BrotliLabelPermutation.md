# What a label permutation can change

[PermutedBook](../RCompress/Formats/Brotli/Snapshots/Pages/PermutedBook.lean) tests discovery order, reversed order and descending frequency. Compute one frequency per distinct mask before sorting. Then apply the minimum-width labeling to the same positions in each order. Coverage and distinctness transport across the permutation, so global width depends only on the number of distinct entries. The maximum significant value of the mask table also remains fixed.

Ordering can change locality and individual page widths. Precounting costs NU simple comparisons for N words and U distinct values in the reference calculation. A fused histogram builder could reuse the labels computed while discovering the support. The count excludes sort comparisons and new label lookup costs.

[MLOrderStudy](../Experiments/MLOrderStudy.lean) compares six page sizes for each order and retains their best and worst directory-plus-label values in [MLOrder](Data/MLOrder.csv). Reproduce with `lake exe LabelMenuStudy MLOrder | cmp - Research/Data/MLOrder.csv`.
