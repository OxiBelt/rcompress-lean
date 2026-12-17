# A fieldwise proof for all population-count stages

[ParallelPopcount](../RCompress/Formats/Brotli/Segmentation/ParallelPopcount.lean) doubles the span at each step. For each output ordinal i, the contributing earlier fields are 2i and 2i+1. Their intervals partition the target interval and the carry lemma licenses the packed addition. The final function is total also at height zero.

This is an abstract SIMD equivalence theorem over bit fields. The executable Lean integer can exceed a machine register. A later implementation would need to price data movement, carries across physical words and the available instruction set.

[MCSweepStudy](../Experiments/MCSweepStudy.lean) records the checks in [MCSweep](Data/MCSweep.csv). Reproduce with `lake exe BrotliPhasesStudy MCSweep | cmp - Research/Data/MCSweep.csv`.
