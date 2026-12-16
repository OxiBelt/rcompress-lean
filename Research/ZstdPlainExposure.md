# How far can the robust policy exceed plain storage

[PlainCeiling](../RCompress/Formats/Zstd/Templates/Schedule/Robust/PlainCeiling.lean) compares a non-final choice with the local optimum and bounds that by the raw or RLE baseline. Add the allowed premium at each cut, treating the final batch as exact. This bound remains true even for a preinstalled origin.

Positive-premium protection changes the fallback guarantee. It may produce a larger body than storing every block plainly. The measured alternating sequence shows a systematic gap rather than an isolated final rounding effect. Use zero cap if the storage guarantee is a hard requirement.

[KRFallbackStudy](../KRFallbackStudy.lean) records nine allowance settings across nine repetition counts in [KRFallback](Data/KRFallback.csv). Reproduce with `lake exe KRFallbackStudy | cmp - Research/Data/KRFallback.csv`.
