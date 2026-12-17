# A support test over all legal histories

[PackedComparisons](../RCompress/Algorithms/Reservation/PackedComparisons.lean) uses [frontier coverage](ReservationCover.md) to compare the proposed choice with every valid history. Nonnegative coefficients preserve coordinatewise improvements. The compact decision therefore answers the global question. At 2^24−16 the kernel also checks exactly which two records can minimize the score.

[NVTestStudy](../Experiments/NVTestStudy.lean) enumerates every ceiling through 16,382 in [NVTest](Data/NVTest.csv). Of these, 7,140 have at least one unsupported point. Choose a separate frontier per workload, with either directional budget query available. A linear coefficient sweep cannot generally recover every meaningful tradeoff. Reproduce with `lake exe GrowthWeightsStudy NVTest | cmp - Research/Data/NVTest.csv`.
