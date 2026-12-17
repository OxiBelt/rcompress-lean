# Rounding down preserves the required growth

[RoundedGrowth](../RCompress/Algorithms/Reservation/RoundedGrowth.lean) takes the multiplier against demand x+1. Relative to the previous capacity x the extra a/d exceeds one when a>d. This absorbs any floor loss, including at the smallest capacities. The upper product bound pays for the held array and adding the old x pays for the transition under p ≥ a+d.

[NMNextStudy](../Experiments/NMNextStudy.lean) covers denominators through 31 and old lengths through 4,096 in [NMNext](Data/NMNext.csv). Keep the origin at the new demand. Rounding a multiple of x itself could leave small capacities unchanged. Reproduce with `lake exe ReservationJointStudy NMNext | cmp - Research/Data/NMNext.csv`.
