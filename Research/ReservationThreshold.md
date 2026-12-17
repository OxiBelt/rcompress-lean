# Check the first request in each capacity interval

[OnlineLimits](../RCompress/Algorithms/Reservation/OnlineLimits.lean) specifies validity by quantifying over all stopping lengths. The prices are constant between allocations, while increasing demand can only increase the available budget. It suffices to test the first length served by a new destination. Conversely this length is one of the required stopping points. Removing a final reservation preserves every test at earlier lengths.

[NLAllStudy](../Experiments/NLAllStudy.lean) enumerates schedules up to ceiling twelve and compares the two tests under eight traffic multipliers. The counts in [NLAll](Data/NLAll.csv) record the sizes of the comparison sets. Recomputing earlier sums on the reference list adds work. A practical scan keeps the earlier cumulative total in a register. Reproduce with `lake exe ReservationLimitsStudy NLAll | cmp - Research/Data/NLAll.csv`.
