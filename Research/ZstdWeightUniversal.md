# An exact oracle for any fixed complete Zstandard book

[WeightOptimum](../RCompress/Formats/Zstd/Huffman/Alternating/WeightOptimum.lean) recovers the weights by applying the depth-to-weight involution to every width and discarding the final inferred entry. Therefore every description of the same book competes on the same weight sequence. The full method cover and a prior constructive dyadic upper bound guarantee a nonempty minimum no longer than 108 bytes.

This is an existence and correctness theorem for the explicit Lean oracle. Evaluating its entire twelve-slot list is impractical at the [measured search scale](ZstdWeightSearchBudget.md). It optimizes a fixed book. Changing the book or the literal sequence changes the problem.

[KMProofAllStudy](../KMProofAllStudy.lean) checks weight recovery, two bounded menus and a dense reference in [KMProofAll](Data/KMProofAll.csv). Reproduce with `lake exe KMProofAllStudy | cmp - Research/Data/KMProofAll.csv`.
