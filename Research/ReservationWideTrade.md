# Break-even prices for the reverse pass

[ReplayFrontier](../RCompress/Algorithms/Reservation/ReplayFrontier.lean) writes S for scalar bit cost times F(v), L for setup plus word price times loads, and C for the count operations. For positive v, C is positive. If L ≥ S, no nonnegative count price wins. Otherwise the highest integer price producing a strict saving is floor((S−L−1)/C). The subtraction of one is required because ties do not strictly improve the objective.

[NRStatsStudy](../Experiments/NRStatsStudy.lean) records the chosen weights separately in [NRStats](Data/NRStats.csv). At 32,768 with factors 3, 4, 4 and unit scalar and word prices, setup two permits at most 62 units per masked count. Raising the load price to four and setup to eight lowers this to 59. Under other small-workload controls even a free count may fail to recover setup.

For a future implementation include shift, masking, accumulation and any carry overhead in the applicable charges. No cost assignment here establishes speed on a particular processor. Keep the dense and direct alternatives visible when comparing complete planner workloads. Reproduce with `lake exe GrowthWordsStudy NRStats | cmp - Research/Data/NRStats.csv`.
