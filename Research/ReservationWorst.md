# Independent minimax objective

[RegretObjective](../RCompress/Algorithms/Reservation/RegretObjective.lean) defines F(n) from the [exhaustive terminal solver](ReservationOracle.md). For a valid schedule through v the worst excess is the maximum of B(n)−F(n) over n = 1 through v. The maximum at v = 0 defaults to zero. The proof obtains a valid competitor at each stop by clipping the input, so the missing-oracle default is never used for a legal policy. The direct definition in [actual stopping costs](ReservationActual.md) remains independent of this evaluation.

[NSSpecStudy](../Experiments/NSSpecStudy.lean) checks the maximum by enumerating every shorter competitor in [NSSpec](Data/NSSpec.csv). For this optimization query the primary objective is the largest excess, with terminal writes as an explicit secondary objective. Other tradeoffs between the two remain relevant to different workloads. Reproduce with `lake exe GrowthRegretStudy NSSpec | cmp - Research/Data/NSSpec.csv`.
