# Permanently dropping infeasible predecessors

[AffordableRow](../RCompress/Algorithms/Reservation/AffordableRow.lean) asks whether the target y equals or falls below the [affordability limit](ReservationExtension.md) computed at i with F(i) already paid. The caller supplies i < y. The [earliest extension result](ReservationEarliest.md) permits using the cheapest prefix. If the test fails then any hypothetical extension to z ≥ y could have been shortened to y, a contradiction. Intervals of skipped candidates can therefore be joined or carried to a larger target.

[NNProbeStudy](../Experiments/NNProbeStudy.lean) checks each queried predecessor against every accepted history through ceiling nine in [NNProbe](Data/NNProbe.csv). Of 1,444 misses none revived in 5,392 additional checks through ten. The proof requires no ordering of affordability limits across different rows. Reproduce with `lake exe GrowthTableStudy NNProbe | cmp - Research/Data/NNProbe.csv`.
