# Exact minimax excess for factors two, three and four

[ClosedMinimax](../RCompress/Algorithms/Reservation/ClosedMinimax.lean) identifies the reach shape as H(x) = 2(x+1), with parent floor((v−1)/2). Its inverse paths agree with the [binary terminal optimum](ReservationBinary.md) by uniqueness. The endpoint recurrence yields the closed powers-of-two identity and the earlier depth theorem immediately gives the minimax excess.

[NTTwoStudy](../Experiments/NTTwoStudy.lean) checks the endpoints of the layer containing each selected ceiling in [NTTwo](Data/NTTwo.csv). Fourteen small rows also check the full exhaustive minimax option. At zero the length and excess are zero. Reproduce with `lake exe GrowthDirectStudy NTTwo | cmp - Research/Data/NTTwo.csv`.
