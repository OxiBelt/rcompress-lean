# No coordinate can improve at the exact price

[Undominated](../RCompress/Algorithms/Reservation/Undominated.lean) uses effective growth to compare a competitor at no greater live, transient or write budget. A smaller speed violates the [strict inequality](ReservationSlope.md) at the allowed price. Equal speed requires both memory bounds at equality and forces equality in the traffic constraint. For d < a ≤ 2d use m = a−d and the integer triple (am, (a+d)m, a²) with denominator dm.

[NMOptimalStudy](../Experiments/NMOptimalStudy.lean) searches for strict improvements under each sampled triple in [NMOptimal](Data/NMOptimal.csv). Holding the comparison grid fixed can hide improvements between two representable values. This is why the final efficiency statement must quantify over refinements. Reproduce with `lake exe ReservationCurveStudy NMOptimal | cmp - Research/Data/NMOptimal.csv`.
