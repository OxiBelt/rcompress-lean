# Exact incremental requests

[GrowTable](../RCompress/Algorithms/Reservation/GrowTable.lean) fills one row per recursive call, stopping at the first failed step. A correct starting table of size s and a request for k further rows produce either a correct table of size s+k or the first missing size below that goal. Splitting k into m and n and sequencing the two results gives identical states and counters or identical failures.

[NNRunStudy](../Experiments/NNRunStudy.lean) exercises every split in [NNRun](Data/NNRun.csv). This reuse law applies while planning with the same budget. A decoder that already committed to a particular allocation history may be unable to follow a different optimal path when its ceiling changes. Reproduce with `lake exe GrowthTableStudy NNRun | cmp - Research/Data/NNRun.csv`.
