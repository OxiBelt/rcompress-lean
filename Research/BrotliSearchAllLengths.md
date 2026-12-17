# A single transform-count bound across every base length

[AllLengths](../RCompress/Formats/Shared/Search/AllLengths.lean) proves that each class column can contribute in at most one row. The only ambiguous length case is complete omission, which spends zero directory probes. Sum the number of available ranks over the original class partition once.

This argument assumes distinct requested lengths and the smaller-side rule. It bounds directory probes. A direct implementation can still visit many uncharged page guards and allocate unused tables. [LXCeilingStudy](../Experiments/LXCeilingStudy.lean) inspects the extent-only eligibility envelope before exact affix matching in [LXCeiling](Data/LXCeiling.csv). Reproduce with `lake exe BrotliLengthsStudy LXCeiling | cmp - Research/Data/LXCeiling.csv`.
