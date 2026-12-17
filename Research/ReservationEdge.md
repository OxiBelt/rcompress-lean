# The maximum capacity at each depth

[LastOfLevel](../RCompress/Algorithms/Reservation/LastOfLevel.lean) applies the [inverse inequality](ReservationShape.md) recursively. Endpoints satisfy P(E(k+1)) = E(k), so their optimal chain consists exactly of all previous positive endpoints in reverse chronological order. Thus L(E(k)) = k, while a depth k+1 target lies strictly above E(k) and at most at E(k+1).

[NTJoinStudy](../Experiments/NTJoinStudy.lean) checks both sides of the depth comparison in [NTJoin](Data/NTJoin.csv). The largest exponential endpoints are evaluated symbolically as natural numbers. A physical port must guard the high endpoint calculation when it can overshoot the requested ceiling. Reproduce with `lake exe GrowthLevelsStudy NTJoin | cmp - Research/Data/NTJoin.csv`.
