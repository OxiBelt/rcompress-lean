# A failure-safe storage envelope

[PreferredStorage](../RCompress/Formats/Brotli/Snapshots/Pages/PreferredStorage.lean) classifies and packs each word using the supplied tile method. If the label support exceeds the limit, if a directory cannot be materialized or if the chosen row is larger than raw storage, keep the raw mask array. Otherwise retain just the chosen row and its lookup closure. The guard is on retained array payload. Temporary buffers and construction time require separate accounting.

The verified builder handles arbitrary label traces and the actual queried source length up to 31. This permits installation into the previous static resolver without assuming that the abstract word list has the exact declared population.

[MLCacheStudy](../Experiments/MLCacheStudy.lean) uses repeated constants, distinct integers, coarsely varying runs and the order counterexample family. The varied capacity limits and all absent-index tests are recorded in [MLCache](Data/MLCache.csv). Reproduce with `lake exe LabelMenuStudy MLCache | cmp - Research/Data/MLCache.csv`.
