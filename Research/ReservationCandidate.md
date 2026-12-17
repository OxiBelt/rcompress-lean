# One legal schedule per feasible jump threshold

[ThresholdParent](../RCompress/Algorithms/Reservation/ThresholdParent.lean) observes that the largest allowed index k = L(v)−1 sends the [pivot](ReservationPivot.md) to E(k). This is still below v. Every candidate lies between the original parent P(v) and that endpoint. Both have the same depth. The local reach criterion justifies adding v to the cheapest prefix at the computed parent.

[NUParentStudy](../Experiments/NUParentStudy.lean) prices and validates each resulting path in [NUParent](Data/NUParent.csv). A ceiling of 32,768 under doubling has fifteen distinct parents, whereas 2^24−16 has just four despite twenty-three candidate positions. All candidates have minimum depth in this regime. Reproduce with `lake exe GrowthJumpsStudy NUParent | cmp - Research/Data/NUParent.csv`.
