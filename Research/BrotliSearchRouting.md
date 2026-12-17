# Invert the possible output lengths for each class

[UniqueCoreLength](../RCompress/Formats/Shared/Search/UniqueCoreLength.lean) subtracts the two affix lengths only after checking that they fit. If they consume less than the target, add the number omitted to the remaining size. This solves the saturating equation max(n−omit,0) = remaining. If affixes consume the whole target then all n up to the omission count are possible. Insufficient target length rejects immediately.

The positive-core uniqueness proof works for all natural omission counts. The six observed lengths correspond to a maximum omission of nine and the dictionary floor of four bytes. [LXExtentStudy](../Experiments/LXExtentStudy.lean) uses six affix totals through the 510-byte limit in [LXExtent](Data/LXExtent.csv). Reproduce with `lake exe BrotliLengthsStudy LXExtent | cmp - Research/Data/LXExtent.csv`.
