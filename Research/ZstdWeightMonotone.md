# The optimum is nondecreasing with the alphabet origin

[OriginOrder](../RCompress/Formats/Zstd/Huffman/Reduction/OriginOrder.lean) takes the shortest description at the larger origin. Remove the surplus leading zeros by the trace transformation. The shorter sequence is precisely the explicit weight list at the smaller origin, so its minimum is at most the cost of this constructed rival.

The proof gives monotonicity even when the minimizing table changes and ties are broken differently. It does not by itself prove the experimentally located breakpoints. Those can be checked with individual witnesses and lower bounds.

[KOCurveStudy](../KOCurveStudy.lean) groups the exhaustive winner vector into contiguous ranges in [KOCurve](Data/KOCurve.csv). Reproduce with `lake exe KOCurveStudy | cmp - Research/Data/KOCurve.csv`.
