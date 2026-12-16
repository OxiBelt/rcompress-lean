# A sharp candidate envelope for plain-storage excess

[AmortizedExpansion](../RCompress/Formats/Zstd/Templates/Schedule/Robust/AmortizedExpansion.lean) threads the potential through every non-final batch and uses the regular optimum on the final batch. The initial potential is zero and the terminal credit component is at most six. An empty or single-batch input instead uses the direct no-premium result.

Intersect this envelope with the earlier cap c min(b,6). A port that must reserve output capacity can add the smaller bound to the plain body price. It can further bound the plain body by the input plus three bytes per block. Include the six-byte frame header separately.

[KRAmortizedStudy](../KRAmortizedStudy.lean) compares both envelopes and zero-premium pricing in [KRAmortized](Data/KRAmortized.csv). Reproduce with `lake exe KRAmortizedStudy | cmp - Research/Data/KRAmortized.csv`.
