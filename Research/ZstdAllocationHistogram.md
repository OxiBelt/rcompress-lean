# Compile demand in one pass

[FrequencyCache](../RCompress/Formats/Zstd/Catalogue/Allocation/FrequencyCache.lean) folds over original frames. At a standard frame, read the current counter with default zero and insert the incremented value. A skip does nothing. Induction on the suffix gives each final counter as the original value plus the number of occurrences. No request list is needed in that counting loop.

[NJTreeStudy](../Experiments/NJTreeStudy.lean) compares a single per-key pass with the tree construction in [NJTree](Data/NJTree.csv). The two quantities measure logical visits and updates. Ordered-map lookups, insertion, comparisons and allocation are separate costs. The baseline scans once per distinct candidate key. These counts do not establish actual execution time. Reproduce with `lake exe AllocationCostStudy NJTree | cmp - Research/Data/NJTree.csv`.
