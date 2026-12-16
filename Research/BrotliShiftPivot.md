# One controlling group for a mixed-width word

[LargestModulus](../RCompress/Formats/Brotli/Scalars/LargestModulus.lean) restricts attention to the first group in first-only mode and all groups otherwise. Among participating groups, ties go to the earliest maximum. The empty case uses a zero phase in modulus one. The moduli form a chain under divisibility, so the maximum is the least common multiple.

A linear implementation needs only the incumbent position, modulus and payload. Stable tie handling matters when storing phase data for later queries. In particular a later group can have the same width with a different value.

[LSPivotStudy](../LSPivotStudy.lean) records the checks in [LSPivot](Data/LSPivot.csv). Reproduce with `lake exe LSPivotStudy | cmp - Research/Data/LSPivot.csv`.
