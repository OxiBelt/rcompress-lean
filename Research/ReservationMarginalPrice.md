# A universal marginal cost for a changed parent

[PowerMarginal](../RCompress/Algorithms/Reservation/PowerMarginal.lean) compares H^k(x+1) with H^k(x). Their capacity difference is 2^k, and summing the differences of the associated optimal histories gives a price increment of 2^(k+1)−2+D(x). When the [next pivot changes](ReservationBitStep.md), its canonical threshold requires D(x) = 1. This leaves the exact marginal price. A repeated parent has no added cost.

[NVEdgeStudy](../Experiments/NVEdgeStudy.lean) checks the formula on both branches in [NVEdge](Data/NVEdge.csv). The transition index controls the price, but the next retained position can be several indices away. That gap controls the benefit. Reproduce with `lake exe GrowthWeightsStudy NVEdge | cmp - Research/Data/NVEdge.csv`.
