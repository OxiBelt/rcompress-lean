# How many inverse steps are needed

[InverseDepth](../RCompress/Algorithms/Reservation/InverseDepth.lean) considers the rounded forward map x ↦ floor(a(x+1)/d), with a = min(h,p−d). Any v covered by k applications from zero has an inverse parent covered by k−1 applications when v is positive. Induct on k and apply the earlier [exponential growth result](ReservationLayers.md). If a ≥ 2d each parent is strictly less than half its positive target. Thus v < 2^k already implies at most k inverse events.

[NOLogStudy](../Experiments/NOLogStudy.lean) checks actual lengths against both bounds in [NOLog](Data/NOLog.csv). The half-bound column uses v when the stronger condition is absent. Large cases manipulate arbitrary-precision budgets. A word-operation estimate must include the cost of expressing those integers and the output list. Reproduce with `lake exe GrowthInverseStudy NOLog | cmp - Research/Data/NOLog.csv`.
