# One bounded decision pass

[RegretDecision](../RCompress/Algorithms/Reservation/RegretDecision.lean) builds the budget with the [exact additional constraint](ReservationThresholdLaw.md) and asks only for feasibility. A successful decision needs no backtracking. The local scan returns either a complete table or an obstruction, and the decision preserves the actual probe count. Monotonicity follows from relaxing the added cumulative limit.

[NSCheckStudy](../Experiments/NSCheckStudy.lean) sweeps successive integer allowances in [NSCheck](Data/NSCheck.csv). At ceiling 511 with factors 2, 3, 4 the first success is 502. For the forced-unit control the first success is zero. Early rejection can be cheaper than filling all rows, so count actual probes as well as queries. Reproduce with `lake exe GrowthRegretStudy NSCheck | cmp - Research/Data/NSCheck.csv`.
