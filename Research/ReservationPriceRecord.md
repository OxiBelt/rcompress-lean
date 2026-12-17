# First occurrence of the largest increment

[RecordIncrement](../RCompress/Algorithms/Reservation/RecordIncrement.lean) compares the optimal prices at E(k) and E(k)+1. Before and after the boundary the [predecessors](ReservationStepSize.md) are the corresponding pair at the previous level. The price difference is one plus the previous boundary difference. The first step costs one, proving the exact value by induction. Earlier increments obey the [depth bound](ReservationIncrement.md).

[NTSlopeStudy](../Experiments/NTSlopeStudy.lean) verifies record values for doubling and three constant increases in [NTSlope](Data/NTSlope.csv). The earlier comparisons are capped at 512 per record. A later price increment can also tie the record. The earliest occurrence determines the cheapest way to use it. Reproduce with `lake exe GrowthLevelsStudy NTSlope | cmp - Research/Data/NTSlope.csv`.
