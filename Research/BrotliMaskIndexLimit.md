# Exactly 42 bits for fresh words and 43 with arbitrary arrivals

[StandaloneMinimum](../RCompress/Formats/Brotli/Snapshots/StandaloneMinimum.lean) allows any function from source words to b-bit indices and any decoder from those indices to two start masks. The decoder knows the length and incoming state. It receives no original bytes. Its image must cover the proved language. Conversely the position of a pair in that language encodes it, and indexed retrieval recovers it. The width function is zero for at most one result and otherwise 1 + floor(log₂(count − 1)).

The result concerns worst-case fixed-width reporting over all source words of each given length. It does not charge a decoding table or cover observation-conditioned codes, known dictionary subsets, variable-length coding or recovery with the original source. The existence construction is deliberately exponential. Later ordinal algorithms replace it.

[MIWidthStudy](../Experiments/MIWidthStudy.lean) checks the strict lower-bit deficit and the fitting upper bound in [MIWidth](Data/MIWidth.csv). The per-state enumeration stops at length six, while the theorems use no enumeration-size assumption. Reproduce with `lake exe MaskLanguageStudy MIWidth | cmp - Research/Data/MIWidth.csv`.
