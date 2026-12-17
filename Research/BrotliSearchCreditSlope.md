# Identify which alternative can delay an opening

[CreditDirection](../RCompress/Formats/Shared/Search/Share/CreditDirection.lean) rewrites credit as the minimum of (W−1)TQ and the positive part of 4T+WQ−TQ when W is positive. If W≤T, the latter cannot increase with Q. If T≤W and both T and Q are positive, it already exceeds W.

A term that can make a shared decision change from closed to open must therefore pass through the low end of the scan saving. This local observation will rule out most possible gaps without bounding the number of classes.

[LZWideStudy](../Experiments/LZWideStudy.lean) records the checks in [LZWide](Data/LZWide.csv). Reproduce with `lake exe BrotliFileStudy LZWide | cmp - Research/Data/LZWide.csv`.
