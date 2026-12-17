# Counter-coded initial masks with zero extension

[GroupMasks](../RCompress/Formats/Brotli/Snapshots/Order/GroupMasks.lean) reuses the two-function counter interface as a word codec. For ordinal masks, the largest value depends on the alphabet. A 16-bit slot covers sixteen labels regardless of the number of pages. This differs from the frequency table, whose capacity depends on the page count.

A stored entry has a valid array position and an exact mask encoding. The lookup beyond the array returns zero because any group starting there is empty. The initial array never needs more than 4,096 positions for rows through 32,768 ordinals.

[MRInitStudy](../Experiments/MRInitStudy.lean) records narrow and wide failures separately around the eight- and sixteen-label cutoffs. [MRInit](Data/MRInit.csv) includes out-of-range position probes and length 32,769 as an allocation control. Reproduce with `lake exe RangeMasksStudy MRInit | cmp - Research/Data/MRInit.csv`.
