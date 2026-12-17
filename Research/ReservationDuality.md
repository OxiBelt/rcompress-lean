# Joint feasibility through either frontier query

[ProfileWindows](../RCompress/Algorithms/Reservation/ProfileWindows.lean) compares a proposed pair of caps with the [complete descriptors](ReservationDescriptor.md). A fitting point realizes both objectives. Any feasible history has a no-worse point. Equivalently solve for minimum writes at fixed excess, or minimum excess at fixed writes, and check the remaining coordinate. This handles the zero-ceiling singleton in the same interface.

[NUCasesStudy](../Experiments/NUCasesStudy.lean) perturbs both coordinates of every point by one in both directions in [NUCases](Data/NUCases.csv). The 666 controls include 135 at 32,768 and 207 at 8,388,608. The objectives are charged separately per workload. This theorem does not combine unrelated file sizes or resource profiles into one ranking. Reproduce with `lake exe GrowthFrontierStudy NUCases | cmp - Research/Data/NUCases.csv`.
