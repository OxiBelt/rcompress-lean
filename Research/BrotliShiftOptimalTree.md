# An optimal balanced reduction for fixed constraints

[ParallelConstraints](../RCompress/Formats/Brotli/Scalars/ParallelConstraints.lean) halves an input list recursively with a proof of strict length decrease. The resulting leaf order is identical. Combining the construction with the two capacity inequalities proves joint optimality without relying on an empirical search over tree shapes.

This comparison holds the leaf multiset fixed. It excludes online rejection and any prefilter that changes the number of constraints. A future lane implementation can schedule adjacent pair reductions without allocating the explicit tree used for reasoning.

[LTScheduleStudy](../LTScheduleStudy.lean) records the checks in [LTSchedule](Data/LTSchedule.csv). Reproduce with `lake exe LTScheduleStudy | cmp - Research/Data/LTSchedule.csv`.
