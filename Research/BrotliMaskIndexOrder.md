# Matching the enumeration order exactly

[IndexedLanguage](../RCompress/Formats/Brotli/Snapshots/IndexedLanguage.lean) states table soundness only for shorter lengths and physical incoming states. Each current byte consumes one position. Every child lies in the physical state grid. After choosing a child, the same table is therefore sound on the smaller problem.

The reference language concatenates lists whose heads have been prepended. The proof uses list indexing on each side of the first concatenation boundary. The result handles invalid ranks as well as successes, and fixes the exact order of all children. Changes to the classifier's deduplication order require the corresponding change in ranking and inversion.

[MJAtStudy](../Experiments/MJAtStudy.lean) walks individual children and checks the full parent array at their computed starts plus every residual. The direct reference in [MJAt](Data/MJAt.csv) is practical at these small lengths only. Reproduce with `lake exe MaskRankStudy MJAt | cmp - Research/Data/MJAt.csv`.
