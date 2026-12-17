# Strict tradeoffs through the doubling point

[TradeSlope](../RCompress/Algorithms/Reservation/TradeSlope.lean) takes d < b < a ≤ 2d. The difference b²(a−d) − a²(b−d) factors as (a−b)(d²−(a−d)(b−d)). Both factors are positive, including at a = 2d. An exact numerator at a therefore fails the feasibility test at b. No differentiability or machine division is required.

[NMSlopeStudy](../Experiments/NMSlopeStudy.lean) records the minimum gap at each sampled denominator through 256 in [NMSlope](Data/NMSlope.csv). Use cross products at adequate precision to order close profiles. Rounding first may erase the distinction. Reproduce with `lake exe ReservationCurveStudy NMSlope | cmp - Research/Data/NMSlope.csv`.
