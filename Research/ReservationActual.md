# The cost of actually stopping

[EarlyRegret](../RCompress/Algorithms/Reservation/EarlyRegret.lean) studies a policy chosen before the actual stopping demand is known, with a maximum v. For each n from one through v compare the entire bill B(n) already paid against the cost of every valid policy ending exactly at n. A regret allowance g means all these inequalities hold with additive slack g. The offline competitors use the same budget function.

The [clipped policy](ReservationClipping.md) would have paid B(n) minus the difference between the current reservation and n. The proof shows this exactly. Since clipping remains valid, excess at any stop is at least that unused capacity. Thus a regret budget also bounds the difference between live capacity and demand.

[NSLossStudy](../Experiments/NSLossStudy.lean) separates the two terms in [NSLoss](Data/NSLoss.csv). Actual excess summed to 297,739 writes, of which 268,298 remained after clipping. These are totals over the explicitly enumerated controls without any assumed workload distribution. Reproduce with `lake exe GrowthRegretStudy NSLoss | cmp - Research/Data/NSLoss.csv`.
