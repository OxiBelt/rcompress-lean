# Recovering a prefix witness after appending a job

[BoundaryCondition](../RCompress/Formats/Zstd/Templates/Schedule/Robust/BoundaryCondition.lean) first proves that concatenating a fixed path and an optimal suffix gives a valid upper bound for the whole problem. Splitting the whole optimum then forces the selected suffix to attain its conditional minimum. No independent tie order is required of this suffix.

With a one-job extension, the last job is either plain or marked at position zero. Original marks have strictly positive shifted counts. Drop the added mark if present, then decrement all survivors. This avoids relying on the new job being coded when installation ties storage.

[KRJoinStudy](../KRJoinStudy.lean) records the number of distinct exits and prefix changes in [KRJoin](Data/KRJoin.csv). Reproduce with `lake exe KRJoinStudy | cmp - Research/Data/KRJoin.csv`.
