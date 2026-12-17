# Price jumps greater than one

[RepeatedGain](../RCompress/Algorithms/Reservation/RepeatedGain.lean) uses the exact parents at consecutive targets H(x) and H(x)+1. Their price difference consists of one new slot and the [increase at x](ReservationMarginal.md). At any other y, the least parent of y can still reach y+1. Equal parents imply a price difference of exactly one. This also proves D(y) ≤ D(P(y))+1 for every y.

[NUStepStudy](../Experiments/NUStepStudy.lean) checks each recurrence and reports the maximum observed increase separately by shape in [NUStep](Data/NUStep.csv). The distinction is between actual endpoints of the maximum-growth map on all capacities and endpoints visited by one particular policy. Reproduce with `lake exe GrowthJumpsStudy NUStep | cmp - Research/Data/NUStep.csv`.
