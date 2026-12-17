# The record test for efficient limits

[SnapshotDominance](../RCompress/Formats/Brotli/Segmentation/SnapshotDominance.lean) compares storage in slots and total paired snapshot constructions. A bill dominates another if neither coordinate is larger and at least one is smaller. Increasing the common cap changes storage whenever any row is still growing. Once two distinct limits have the same storage, every row already fits at the smaller limit and the two hit predicates coincide on every request.

Consequently no later limit can dominate a current bill. To test a new storage amount, compare builds with the smallest previous value. A tie at larger storage loses. Equal bills after saturation are efficient together or inefficient together. Return just one representative when exporting a frontier.

[MGFrontStudy](../Experiments/MGFrontStudy.lean) uses a synthetic population vector with four nonempty rows, ten addresses, every subset of them, five repeat factors and twenty limits. It compares the record criterion with the complete square in [MGFront](Data/MGFront.csv). No dictionary contents are needed to reason about addresses. Reproduce with `lake exe BrotliCapStudy MGFront | cmp - Research/Data/MGFront.csv`.
