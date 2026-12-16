# An exact partition for arbitrary byte words

[WordPartition](../RCompress/Formats/Brotli/Scalars/WordPartition.lean) takes the requested number of bytes at each start and recurses on the remainder. Width is positive and bounded, so this is a linear scan in a model with constant work per byte and group. The inductive Partition predicate specifies a permissible sequence without running that scan.

A streaming walker needs to keep at most three unresolved bytes before the next input arrives. The executable list model materializes the groups for proofs. That allocation is outside the carry bound.

[LSSplitStudy](../LSSplitStudy.lean) records the checks in [LSSplit](Data/LSSplit.csv). Reproduce with `lake exe LSSplitStudy | cmp - Research/Data/LSSplit.csv`.
