# Every directed toll has a real one-block witness

[RealContinuations](../RCompress/Formats/Zstd/Templates/Schedule/Robust/RealContinuations.lean) uses an empty chunk for the absent target. Its plain cost is three and no coded choice wins. For origin a use 2H(a)+9 copies of the first byte followed by a+15. The span forces exactly that table, and the distinct last byte excludes RLE.

The reuse price is 13+H(a). Plain storage costs another H(a). Starting cold, installing and storing plain tie. Starting with that table, reuse saves exactly the credit. Thus these small continuations expose all directional differences even when the future is restricted to actual inputs.

[KRProbeStudy](../KRProbeStudy.lean) records lengths, warm and cold prices and all-direction checks in [KRProbe](Data/KRProbe.csv). Reproduce with `lake exe KRProbeStudy | cmp - Research/Data/KRProbe.csv`.
