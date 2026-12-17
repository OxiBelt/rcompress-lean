# A compact representation of the frontier

[RegretFrontier](../RCompress/Algorithms/Reservation/RegretFrontier.lean) records j, v+F(j) and v−D(j) for each retained parent. At zero use (0,0,0). The [canonical frontier](ReservationCanonical.md) and the exact [price-jump equation](ReservationLastExcess.md) prove this representation complete. Its persistent payload is three natural numbers per efficient history. The generic cost evaluator may still construct temporary inverse chains while forming prices.

[NUMatchStudy](../Experiments/NUMatchStudy.lean) lists each point in [NUMatch](Data/NUMatch.csv), including cross-checks against the dynamic benchmark through 4,096. In the 32,768 control, one additional terminal write buys the first unit of reduction in maximum excess. The final unit costs 16,383 terminal writes. Neither endpoint should be a universal default. Reproduce with `lake exe GrowthFrontierStudy NUMatch | cmp - Research/Data/NUMatch.csv`.
