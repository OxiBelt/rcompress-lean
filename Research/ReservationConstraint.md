# Bound every possible next capacity under a deficit

[GrowthConstraint](../RCompress/Algorithms/Reservation/GrowthConstraint.lean) does not assume the constructed policy. If the held allowance is active, dy ≤ h(x+1) and h is below 2d. With a binding peak cap, d(x+y) ≤ p(x+1) and p is below 3d. Both imply the common inequality with a conservative additive 3d. The deficit relation includes the case a ≤ d by direct comparison, even when the requested held capacity is extremely small.

[NMClampStudy](../Experiments/NMClampStudy.lean) checks the inequality over direct next-state candidates in [NMClamp](Data/NMClamp.csv). Some coefficient combinations allow no edge from the sampled starting capacities. They remain in the infeasible region and are recorded. Reproduce with `lake exe ReservationJointStudy NMClamp | cmp - Research/Data/NMClamp.csv`.
