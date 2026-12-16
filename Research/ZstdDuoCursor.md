# Forecasting two-state payloads without storing their bits

[PriceScan](../RCompress/Formats/Zstd/Huffman/Alternating/PriceScan.lean) initializes the last two symbols from the first state in each source row. It then folds earlier symbols backwards. Each earlier symbol needs one ranked transition and one addition. Two states and a running price suffice for the numeric recurrence. The list recursion itself retains a pending call per symbol.

Compile only the first requested rows and use the index function on a miss. The cache length has no semantic effect. A port with an indexed source can use a reverse cursor and keep the three numeric fields in registers. Include table construction when comparing workloads that reuse rows infrequently.

[KMViewStudy](../KMViewStudy.lean) records weights, table sizes, update bits and payload bytes in [KMView](Data/KMView.csv). Reproduce with `lake exe KMViewStudy | cmp - Research/Data/KMView.csv`.
