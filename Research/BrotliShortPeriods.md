# All positive integer units through a finite menu

[AllPeriods](../RCompress/Formats/Brotli/Snapshots/Order/AllPeriods.lean) characterizes the useful positive choices by 8u less than the row length L. These are exactly 1 through floor((L−1)/8), using truncated subtraction for L = 0. All larger periods are bounded below by the unpaged case, whose optimum is already present. Units 2^12 and larger cover the entire supported row length.

A complete period scan can be expensive. With K useful periods, at most 3K subset solves are needed. This bound omits row splitting, reward construction and the list of emitted candidates, which also grow with K. The family covers page sizes divisible by eight labels and one uniform period across the row, with one possible short tail. Variable internal cut positions are outside the claim.

[MPManyStudy](../Experiments/MPManyStudy.lean) generates constant-label runs of 16, 24, 40, 48 and 56 positions with and without a three-label extension. [MPMany](Data/MPMany.csv) records 1,611 selected bytes versus 1,854 with the dyadic menu and 2,758 unpaged. The 19-byte maximum saving occurs on seven-label rows with 56-position runs. These are designed workloads. Reproduce with `lake exe TailLayoutsStudy MPMany | cmp - Research/Data/MPMany.csv`.
