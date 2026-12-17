# An oracle in the original address order

[DirectScan](../RCompress/Formats/Shared/Search/DirectScan.lean) deliberately uses the direct dictionary interpreter on IDs in order. It performs no classification, normalization, transposition or preprocessing. The oracle cost is the successful index plus one, or the full capacity. It excludes the construction of the Lean list of indices.

The first-position workload takes a single direct query per target. This is important negative evidence for unconditional precomputation. The same scan can be expensive near the end of the rank order and when no spelling exists. [LWBruteStudy](../Experiments/LWBruteStudy.lean) keeps the six cases per base length in [LWBrute](Data/LWBrute.csv). Reproduce with `lake exe BrotliSearchStudy LWBrute | cmp - Research/Data/LWBrute.csv`.
