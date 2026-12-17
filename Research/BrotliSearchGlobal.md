# Optimize all family activation decisions without a ternary search

[CrossFamily](../RCompress/Formats/Shared/Search/Share/CrossFamily.lean) prepares a list of families meeting their individual opening thresholds. It then chooses each class's best path conditional on its family's decision. Sharing is entirely inside a family, so the lower bounds sum without double counting.

The proof applies to arbitrary nonnegative fees and any number of families. It assumes no single global budget coupling directory choices. [LZAllStudy](../Experiments/LZAllStudy.lean) computes the setup charge independently by collecting and deduplicating the projected keys for each of 2,187 possible assignments per model in [LZAll](Data/LZAll.csv). Reproduce with `lake exe BrotliFileStudy LZAll | cmp - Research/Data/LZAll.csv`.
