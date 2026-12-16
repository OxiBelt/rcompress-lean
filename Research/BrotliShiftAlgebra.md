# Reorder and combine complete group constraints

[MaskAlgebra](../RCompress/Formats/Brotli/Scalars/MaskAlgebra.lean) characterizes a fold from any initial mask by conjunction of membership tests. Extensional uniqueness turns those logical equivalences into executable equalities. This licenses batching, reordering and duplicate elimination after constraints exist.

The proof says nothing about moving byte boundaries or permuting the original word. Begin a parallel reduction only after pairing corresponding groups or proving a safe cut rule.

[LTCombineStudy](../LTCombineStudy.lean) records the checks in [LTCombine](Data/LTCombine.csv). Reproduce with `lake exe LTCombineStudy | cmp - Research/Data/LTCombine.csv`.
