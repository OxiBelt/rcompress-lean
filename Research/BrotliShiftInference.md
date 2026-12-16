# Recover every parameter from a pair of byte words

[ParameterInference](../RCompress/Formats/Brotli/Scalars/ParameterInference.lean) computes the source modulus and phase difference, tests the keys and emits an optional Span. For two words the traversal work is linear in their combined size under bounded group arithmetic. This version can revisit groups and construct both normalized strings. Its result has constant size even for the empty input where all 65,536 parameters work.

The derivation covers both action modes at a fixed choice of mode. A dictionary search still needs to test which of these fields actually occur in the available recipes.

[LSInferStudy](../LSInferStudy.lean) records the checks in [LSInfer](Data/LSInfer.csv). Reproduce with `lake exe LSInferStudy | cmp - Research/Data/LSInfer.csv`.
