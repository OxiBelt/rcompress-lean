# Cheapest schedule under a stopping constraint

[BudgetWitness](../RCompress/Algorithms/Reservation/BudgetWitness.lean) takes k = max(0,v−g−1). If v > 0, k < L(v) is equivalent to g ≥ v−L(v). Any policy with worst excess at most g needs its final predecessor x to have D(x) ≥ v−g. Since D(x) ≥ 1 always, the [least qualifying parent](ReservationPivot.md) must be no larger than x. The construction is valid and the [last-excess formula](ReservationLastExcess.md) gives the requested bound. Its price is least by monotonicity of F.

[NUCapStudy](../Experiments/NUCapStudy.lean) compares every qualifying alternative, checks the predecessor order and validates the chosen price on small doubling problems in [NUCap](Data/NUCap.csv). Values above v−1 default to k = 0. That endpoint is the original terminal optimum. Reproduce with `lake exe GrowthJumpsStudy NUCap | cmp - Research/Data/NUCap.csv`.
