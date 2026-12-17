# Why the predecessor can only move one row

[UnitPredecessors](../RCompress/Algorithms/Reservation/UnitPredecessors.lean) uses H(P(y)) ≥ y. Strict increase on integer capacities raises the right side by at least one after incrementing the parent. Applying the [inverse equivalence](ReservationShape.md) yields the upper step bound. Conversely at y = H(x) no earlier capacity could reach y. At y+1 even x falls short.

[NTUnitStudy](../Experiments/NTUnitStudy.lean) checks constant increases and doubling in [NTUnit](Data/NTUnit.csv). Equal consecutive values of H break this argument. A monotone resource budget by itself is insufficient to justify strict reach growth. Reproduce with `lake exe GrowthLevelsStudy NTUnit | cmp - Research/Data/NTUnit.csv`.
