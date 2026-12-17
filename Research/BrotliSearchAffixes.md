# Strip only disjoint prefix and suffix matches

[AffixSplit](../RCompress/Formats/Shared/Search/AffixSplit.lean) checks the combined length before comparing either end and extracts the middle after consuming the prefix. Both affixes [1] match the ends of [1] separately, yet there is no room for both. On [1,1] the very same affixes succeed with an empty core.

A random-access implementation can compare two disjoint slices and pass the middle by reference. The Lean model uses lists, so reaching the suffix also involves a traversal. Dropping empty results here would remove legitimate omission operations.

[LWFrameStudy](../Experiments/LWFrameStudy.lean) records the checks in [LWFrame](Data/LWFrame.csv). Reproduce with `lake exe BrotliSearchStudy LWFrame | cmp - Research/Data/LWFrame.csv`.
