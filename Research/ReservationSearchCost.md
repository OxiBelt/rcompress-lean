# Exact height and charged search work

[ThresholdBudget](../RCompress/Algorithms/Reservation/ThresholdBudget.lean) takes zero fuel at v ≤ 1 and floor(log₂(v−1))+1 otherwise. This is the least k with max(0,v−1) < 2^k. It bounds the number of calls actually made. If each decision costs at most P predecessor tests and the run makes t calls, its total is at most tP. Search control has logarithmic depth and needs no stored list of prior decision tables.

[NSQueryStudy](../Experiments/NSQueryStudy.lean) records selected thresholds in [NSQuery](Data/NSQuery.csv) using synthetic meters. These large arithmetic cases construct no decoder-sized arrays. For a ceiling of 8,388,608 the height is 23. Baseline construction and extraction of a terminal witness are additional passes. Reproduce with `lake exe GrowthMinimaxStudy NSQuery | cmp - Research/Data/NSQuery.csv`.
