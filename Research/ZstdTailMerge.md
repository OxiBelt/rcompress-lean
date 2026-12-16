# Merging unused positive counts without paying more

[TailMinimum](../RCompress/Formats/Zstd/Huffman/Reduction/TailMinimum.lean) constructs a replacement by induction. Drop zero runs. Keep a leading reservation and advance the insertion point. At a positive count, try the merged positive mass first. If the suffix used only reserved values, the positive count is unchanged. Otherwise the strict extra bit in the suffix covers any possible one-bit increase at the front.

The bound is per description. Saving bits in isolation can leave the same rounded size. No conclusion about FSE payload bits is available until the effect of changing state placement is resolved.

[KOMergeStudy](../KOMergeStudy.lean) finds the cheapest insertion for each trial and records strict improvements and slot counts in [KOMerge](Data/KOMerge.csv). Reproduce with `lake exe KOMergeStudy | cmp - Research/Data/KOMerge.csv`.
