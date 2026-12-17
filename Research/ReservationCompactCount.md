# Separate cursor motion from ring occupancy

[LoadedCells](../RCompress/Algorithms/Reservation/LoadedCells.lean) divides ring state into storage, next write address and occupied count. A put addresses the cursor regardless of the number of readable cells. The latter affects validity and subsequent reads, so the proof tracks it separately. After a load of length n from a valid state the occupied count is the smaller of capacity and old occupancy plus n.

The nonempty case has an additional use. Its first put brings even a synthetic invalid cursor and excess occupancy back within bounds. [OCCountStudy](../Experiments/OCCountStudy.lean) compares the concrete array and cursor with those of a zero-occupancy ring in [OCCount](Data/OCCount.csv). These synthetic states are algebraic controls and need no wire interpretation. Reproduce with `lake exe CompactRingStudy OCCount | cmp - Research/Data/OCCount.csv`.
