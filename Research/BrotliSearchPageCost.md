# Check the gated search against direct lookup

[LengthPlan](../RCompress/Formats/Shared/Search/LengthPlan.lean) assigns one logical probe for each loop element in an issued plan. A word-driven loop has W elements and a rank-driven loop the number of rows in its class. A constant page issues neither loop. The theorem identifies the charge with a condition on the original job, enabling a bound across lengths.

The workload in [LXMerge](Data/LXMerge.csv) from [LXMergeStudy](../Experiments/LXMergeStudy.lean) contains nine queries per base length, including missing populations. Extent tests, bytes compared in the affixes and the preparation of tables remain distinct costs. A direct scan can still win on early hits. Reproduce with `lake exe BrotliLengthsStudy LXMerge | cmp - Research/Data/LXMerge.csv`.
