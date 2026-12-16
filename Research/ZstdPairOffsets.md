# Direct marker offsets for all four lanes

[MarkerPositions](../RCompress/Formats/Zstd/Huffman/Pairs/MarkerPositions.lean) derives the first three zero-based indices 5+w, 5+2w and 5+3w, where w is the predicted jump. The last is the total size minus one. The fourth physical lane has positive extent even when it carries no symbols. This prevents aliasing the third marker.

A checked array implementation can reuse the total-size test as a bounds proof and load the four bytes independently. These are four logical observations. Cache traffic depends on their spacing.

[KLMarkStudy](../KLMarkStudy.lean) reports indices, total size and the number of tests in [KLMark](Data/KLMark.csv). Reproduce with `lake exe KLMarkStudy | cmp - Research/Data/KLMark.csv`.
