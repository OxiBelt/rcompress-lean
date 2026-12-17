# Finite-width tables and rank conversion

[SmallWeight](../RCompress/Formats/Brotli/Snapshots/SmallWeight.lean) retains the recurrence results in UInt64 arrays and converts accessed values back to natural numbers before doing arithmetic. The largest count over physical states and lengths through 31 is below 2⁴³. Every actual ordinal is smaller than its corresponding count. This proves the conversions without assumptions about wrapping.

A 31-byte dictionary bound needs 31 × 12 × 8 = 2,976 logical bytes for the complete table. The reported cost excludes array descriptors and the temporary wide rows used by compilation. Weights are shared across all sources and lengths. A port should compile or embed them once. The proof does not certify evaluating every recurrence in fixed-width arithmetic outside the stated range.

[MJWordStudy](../Experiments/MJWordStudy.lean) compares all stored ordinals with a separate natural-number board in [MJWord](Data/MJWord.csv). The largest sampled ordinal includes arbitrary arrivals. The narrower fresh-word bit count and the whole-grid width are reported separately. Reproduce with `lake exe MaskRankStudy MJWord | cmp - Research/Data/MJWord.csv`.
