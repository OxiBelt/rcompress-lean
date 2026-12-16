# From abstract jobs to exact block charges

[FeasibleBlocks](../RCompress/Formats/Zstd/Templates/Schedule/FeasibleBlocks.lean) instantiates each job with the existing raw or RLE selector, the paired reuse charge and the complete feasible origin interval. For an empty block the plain charge is three bytes. Even before charging its stream the coded block cannot improve that price. Hence the empty interval exception never reaches the active patch.

A port can keep at most sixteen proposals per update. This limit concerns active writes. The reference can still construct the entire allowed interval for an empty chunk. Branching on the price first avoids that work.

[KQLiveStudy](../KQLiveStudy.lean) compares serialized prices and activation widths in [KQLive](Data/KQLive.csv). Reproduce with `lake exe KQLiveStudy | cmp - Research/Data/KQLive.csv`.
