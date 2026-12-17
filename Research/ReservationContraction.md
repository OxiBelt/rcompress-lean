# The exact inverse contraction

[InverseSlope](../RCompress/Algorithms/Reservation/InverseSlope.lean) takes the uncapped memory factor a/d. If dy ≤ a(x+1) then both memory constraints hold, so the least possible x is no greater than floor((dy−1)/a). This proves strict descent even when a = d. Conversely the live constraint gives the direct upper bound when h limits growth. When peak memory limits growth its right side has one extra slot. The proof also shows that the parent is monotone in y.

[NOSlopeStudy](../Experiments/NOSlopeStudy.lean) checks 172,032 targets in [NOSlope](Data/NOSlope.csv). For live and peak factors both three, 2,047 of the first 4,096 positive targets need the extra unit. The column for skipped capacity counts parent gaps larger than one. Reproduce with `lake exe GrowthInverseStudy NOSlope | cmp - Research/Data/NOSlope.csv`.
