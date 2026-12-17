# An adaptive gate before each allocation

[GuardedMarks](../RCompress/Algorithms/Reservation/GuardedMarks.lean) first requires a word for mark zero. At each tentative append compute the [next requirement](ReservationProgressFloor.md) and stop before allocating if either coordinate exceeds the cap. Otherwise move forward. A failed search returns a complete obstruction. On reaching the target, add the exact reconstruction charge to the forward meter and check the result before reading any more bits.

The critical induction covers both outcomes. A later obstruction consumes the highest price of its prefix. A later success consumes at least the final price on the reverse walk alone. Hence the incremental test cannot reject a prefix that could later have finished within the budget.

[NQGrowStudy](../Experiments/NQGrowStudy.lean) exercises both decisions and resource refusals in [NQGrow](Data/NQGrow.csv). Partial work is observable. A refusal does not establish anything about existence of a growth policy. Reproduce with `lake exe GrowthAdmissionStudy NQGrow | cmp - Research/Data/NQGrow.csv`.
