# Two numbers per achievable capacity

[OptimalEntry](../RCompress/Algorithms/Reservation/OptimalEntry.lean) stores an entry at capacity i with cumulative materialized writes F(i) and the previous capacity j. Entry zero is (0,0). Correctness quantifies over actual histories satisfying the [global optimum](ReservationOracle.md) condition. Uniqueness identifies every row independent of search order. For i < j the cost grows by at least j−i, and each nonzero parent chain descends to zero.

[NNCellStudy](../Experiments/NNCellStudy.lean) builds small tables from exhaustive histories in [NNCell](Data/NNCell.csv), checking both F(i) = i+F(parent) and strict growth. The stopping column is capped at eleven. A successful last sample gives no evidence of infeasibility one row later. Reproduce with `lake exe GrowthTableStudy NNCell | cmp - Research/Data/NNCell.csv`.
