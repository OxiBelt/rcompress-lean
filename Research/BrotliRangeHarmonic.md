# Two-sided logarithmic bounds for page queries

[SummaryEnvelope](../RCompress/Formats/Brotli/Snapshots/Order/SummaryEnvelope.lean) groups positive denominators into blocks beginning at powers of two. Every block adds at most M. When 2q ≤ M the entire block contributes at least q times floor(M/(2q)), which is at least M/4. Thus the full scan's query count is Θ(M log M) as M grows. The proof uses integer inequalities throughout.

This concerns how many times the support table is consulted. With sixteen labels, mask cardinality also has a bounded cost per query. The subset solver can still dominate setup on many alphabets. No bound here applies to a sequence of arbitrary menus with unbounded duplication.

[MSReduceStudy](../Experiments/MSReduceStudy.lean) groups every supported M by bit width. [MSReduce](Data/MSReduce.csv) records maximum slack against each bound and maximum observed query count. Reproduce with `lake exe RangeCountsStudy MSReduce | cmp - Research/Data/MSReduce.csv`.
