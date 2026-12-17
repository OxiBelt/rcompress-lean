# Reduce only the eligible families of a mixed bank

[ReducedFamilies](../RCompress/Formats/Shared/Search/Trade/ReducedFamilies.lean) tests the rank counts family by family. An eligible group uses its conditional extremes. A remaining group keeps the separate closed and prepaid trees. Only the proved replacement is used, preserving the unsupported example where posting is essential.

For the ordinary bank, the 121 one-rank classes and 20 projection families imply a reduction from 3^121 assignments to 2^20 candidate combinations before ordinary pruning. The solver composes and prunes subexpressions, so it need not allocate the full reduced product either.

[MAFastStudy](../Experiments/MAFastStudy.lean) records the checks in [MAFast](Data/MAFast.csv). Reproduce with `lake exe BrotliLimitsStudy MAFast | cmp - Research/Data/MAFast.csv`.
