# Worst cases for the scan and for actual replacement

[WorstProbeCost](../RCompress/Algorithms/Reservation/WorstProbeCost.lean) sets the held factor to one and the transient factor to two. [Unit schedules](ReservationUnit.md) force every integer capacity. A traffic factor of v+1 permits success at v, ending with parent v−1. At v = 2r with positive r the factor r instead fails for the first time exactly at v. The prior accounting therefore bounds real instances tightly.

[NNSharpStudy](../Experiments/NNSharpStudy.lean) records matched success and failure controls in [NNSharp](Data/NNSharp.csv). The triangular write total belongs to the proposed decoder schedule. The experiment computes numbers and tables and does not allocate and replace all those decoder arrays. A fast planner can still select an expensive policy when constraints force one. Reproduce with `lake exe GrowthTableStudy NNSharp | cmp - Research/Data/NNSharp.csv`.
