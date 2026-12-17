# A local semantic witness for every transformed output byte

[OwnedRewrite](../RCompress/Formats/Brotli/Segmentation/OwnedRewrite.lean) follows the scalar decomposition until the index falls in the current group. For a later group the proof translates both the marked owner and the result offset by the same prefix length. The first-only control is still active precisely when that prefix is empty.

The bounded leader finder identifies this witness uniquely. Its distance from the output lies inside the requested width, which is at most four. A common vector kernel may thus work on the unchanged input buffer without depending on neighboring output bytes.

[MDMeaningStudy](../Experiments/MDMeaningStudy.lean) records the checks in [MDMeaning](Data/MDMeaning.csv). Reproduce with `lake exe BrotliLanesStudy MDMeaning | cmp - Research/Data/MDMeaning.csv`.
