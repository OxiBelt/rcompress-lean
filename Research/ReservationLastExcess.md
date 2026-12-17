# Exact excess at a chosen parent

[ExactExcess](../RCompress/Algorithms/Reservation/ExactExcess.lean) uses [prefix control](ReservationPrefixBound.md) and j+1 ≤ v. The earlier demands meet the allowance v−D(j). At demand j+1 the policy pays F(j)+v. The offline optimum pays F(j+1), achieving equality. Any alternative prefix ending at j costs at least F(j), so it cannot improve either terminal writes or worst excess.

[NUActualStudy](../Experiments/NUActualStudy.lean) checks every possible last predecessor of the selected shapes through 128 in [NUActual](Data/NUActual.csv). This conclusion relies on the optimal prefix and the local reach criterion. Inferring it for arbitrary stepped budgets would ignore the [counterexamples](ReservationFlatReach.md). Reproduce with `lake exe GrowthJumpsStudy NUActual | cmp - Research/Data/NUActual.csv`.
