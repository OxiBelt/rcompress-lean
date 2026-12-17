# Conserving the sum of cost and reads

[PriceRecovery](../RCompress/Algorithms/Reservation/PriceRecovery.lean) takes (i,F(i),count) to (j,F(i)−i,count+i), using the [rank difference](ReservationPriceRank.md) on exactly the i preceding bits. The one for F(i) itself is excluded. A positive i strictly decreases. The reference price field and the meter sum to a constant along the path. Each local interval starts exactly where the next one ends.

[NPReadStudy](../Experiments/NPReadStudy.lean) checks each transition against the dense table in [NPRead](Data/NPRead.csv). The savings column uses two complete prefix counts as its baseline. Long forced paths can make those repeated scans very costly. The local meter is bounded by the terminal price regardless of path length. Reproduce with `lake exe GrowthRanksStudy NPRead | cmp - Research/Data/NPRead.csv`.
