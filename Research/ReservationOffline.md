# A reusable curve of all offline minimum prices

[OfflineProfile](../RCompress/Algorithms/Reservation/OfflineProfile.lean) defines a faithful curve by the existence of an optimal actual history at each index through v. A successful [forward build](ReservationResume.md) already satisfies this. Return the price at min(n,v). Repeating the final value beyond v gives a globally monotone budget function without affecting any in-range query. If the original target is impossible, return that result before attempting minimax selection.

[NSBaseStudy](../Experiments/NSBaseStudy.lean) compares every selected curve entry with the table in [NSBase](Data/NSBase.csv), including one position beyond each target. Exhaustive comparisons cover the smaller indices. The first pass requires v+1 cells. Its prices can be shared across all threshold decisions and do not depend on g. Reproduce with `lake exe GrowthRegretStudy NSBase | cmp - Research/Data/NSBase.csv`.
