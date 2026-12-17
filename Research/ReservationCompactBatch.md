# Replace the stable batch update under exact equality

[CompactTransfer](../RCompress/Algorithms/Reservation/CompactTransfer.lean) retains direct construction of a larger destination on growth. Only the stable case starts later in the incoming array. Exact ring equality means future address calculations, accounting, malformed-data results and tests of the raw cells remain interchangeable. A new proof for every consuming lookup is unnecessary.

This refinement applies where the complete array is already available and history is unobserved during delivery. Do not apply it while overlapping LZ copies still need intermediate output. [OCBatchStudy](../Experiments/OCBatchStudy.lean) compares the implementation with the original after each packet under every policy in [OCBatch](Data/OCBatch.csv). Reproduce with `lake exe CompactRingStudy OCBatch | cmp - Research/Data/OCBatch.csv`.
