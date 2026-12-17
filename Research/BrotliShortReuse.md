# One prior-page cache for different objectives

[WeightedAccess](../RCompress/Formats/Brotli/Snapshots/Order/WeightedAccess.lean) stores the number of labels, a prepared prior-page access path, one terminal mask and the bonus size. The extreme callbacks add a small term at active covered prefixes. The middle callback tests exactly four chosen labels when the alphabet has more than four. No terminal histogram is needed. The proof identifies the callback at every queried subset and then applies packed-order equivalence.

The reuse count is a hint to the cost selector. Overestimating reuse can pay for a table that sees only one call. Underestimating can repeat scans. Neither alters an answer. The cap covers only new counters. Index arrays, retained masks and the optimization workspace are separate resources. In a future implementation, compute the current prefix cardinality once per key and reuse it across the two terms.

[MPCacheStudy](../Experiments/MPCacheStudy.lean) varies the cap and hint across the byte and word boundary. It checks full orders, with a compact checksum for recording summaries in [MPCache](Data/MPCache.csv). Reproduce with `lake exe TailObjectivesStudy MPCache | cmp - Research/Data/MPCache.csv`.
