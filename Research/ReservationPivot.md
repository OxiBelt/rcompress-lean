# The least qualifying predecessor

[FirstQualifying](../RCompress/Algorithms/Reservation/FirstQualifying.lean) starts at the cheapest memory predecessor P(v). By the [jump test](ReservationJumpSet.md) the desired set is the image of H^k. Its least member at least P(v) is

    J(v,k) = H^k(P^(k+1)(v)).

Indeed any other H^k(y) large enough has y ≥ P^(k+1)(v). Monotonicity and the inverse law give both feasibility and leastness. Increasing k never lowers J. Values through D(J(v,k))−1 produce the same parent.

[NURoundStudy](../Experiments/NURoundStudy.lean) checks the returned index and all earlier admissible positions for the selected thresholds in [NURound](Data/NURound.csv). This operation solves the price jump inequality. Its result need not yet be below the requested target. Reproduce with `lake exe GrowthJumpsStudy NURound | cmp - Research/Data/NURound.csv`.
