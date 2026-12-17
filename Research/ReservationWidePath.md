# Complete reverse reconstruction by price boundaries

[WideReconstruction](../RCompress/Algorithms/Reservation/WideReconstruction.lean) defines a corner using only the mathematical history. It is an event whose cumulative cost is not divisible by 64. Every call adds a full-word difference and a correction for its upper endpoint. The differences telescope, leaving the initial price divided down by 64 plus the number of corners. The load proof telescopes separately, with the initial cached word handled by the caller.

[NRTraceStudy](../Experiments/NRTraceStudy.lean) records these components in [NRTrace](Data/NRTrace.csv). Some workloads place nearly every boundary within a word. A cost model charging only one population operation per distinct word would systematically undercount this case. Reproduce with `lake exe GrowthWordsStudy NRTrace | cmp - Research/Data/NRTrace.csv`.
