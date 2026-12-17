# Three prices at every stopping point

[DemandPrices](../RCompress/Algorithms/Reservation/DemandPrices.lean) represents the actual stopping request explicitly. If the earlier capacity already suffices, no later allocation is charged. Otherwise the new capacity y, the coexistence peak x+y and the prior bill plus y describe the transition. Previous peaks cannot exceed the latest because reservations increase. The implicit zero case incurs no charge.

[NLSemStudy](../Experiments/NLSemStudy.lean) independently simulates a chronological scan from capacity zero for each demand in [NLSem](Data/NLSem.csv). Full allocation wins on total writes at saturation. On the first byte the same eager policy reserves 32 slots. Keep these dimensions separate. Reproduce with `lake exe ReservationLimitsStudy NLSem | cmp - Research/Data/NLSem.csv`.
