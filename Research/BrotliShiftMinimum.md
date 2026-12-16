# Count aliases and select the smallest field

[ScalarCensus](../RCompress/Formats/Brotli/Scalars/ScalarCensus.lean) uses strict order to extract the minimum and the stride law to count aliases. Both operations take constant work after inference. The minimum is by unsigned numeric value. Field length is fixed, so preferring a lower number alone buys no dictionary bytes.

A compressor choosing among existing recipe entries must consider rank, binding order and base-word index separately. A late entry with a small numeric shift may cost a larger source address than an earlier alias.

[LSBenchStudy](../LSBenchStudy.lean) records the checks in [LSBench](Data/LSBench.csv). Reproduce with `lake exe LSBenchStudy | cmp - Research/Data/LSBench.csv`.
