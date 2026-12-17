# Whole-table refinement to direct page tests

[SumCoverage](../RCompress/Formats/Brotli/Snapshots/Order/SumCoverage.lean) folds a stage implementation over increasing bit indices. An induction starting from the scattered histogram proves the partial bit relation after each prefix of stages. The completed relation supplies an independent specification by list counting. Equality of array lengths plus pointwise equality on valid slots even determines equality of all intermediate encoded arrays.

The cost of the direct oracle for N queries and B pages is NB tests. This overstates the real baseline when only some prefixes carry a reward. The deployment comparison below charges direct tests only on active prefixes. For validation, the full cube includes the empty key, all singletons and the full key. At n = 0 the one-slot array already has its final value.

[MOArrayStudy](../Experiments/MOArrayStudy.lean) tests every slot through a 32,768-slot case, empty samples and nonempty samples with duplicate masks. [MOArray](Data/MOArray.csv) reports oracle counts. Reproduce with `lake exe ZetaLayersStudy MOArray | cmp - Research/Data/MOArray.csv`.
