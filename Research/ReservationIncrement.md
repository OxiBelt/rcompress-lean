# A one-event-per-level price increase

[CostIncrements](../RCompress/Algorithms/Reservation/CostIncrements.lean) writes F(v) for the sum of [the inverse chain](ReservationDepthLevels.md). At consecutive positive targets, unchanged parents increase the bill by exactly one. When the parent rises from x to x+1, the increase is one plus F(x+1)−F(x). The [unit jump lemma](ReservationStepSize.md) excludes every other possibility. Applying induction at x bounds the new total increase by the depth of the new chain.

[NTRiseStudy](../Experiments/NTRiseStudy.lean) checks five geometries in [NTRise](Data/NTRise.csv). Under a constant maximum increase every increment in this sample reaches the bound. Under doubling many increases are smaller. This variation matters for selecting the last allocation in a schedule. Reproduce with `lake exe GrowthLevelsStudy NTRise | cmp - Research/Data/NTRise.csv`.
