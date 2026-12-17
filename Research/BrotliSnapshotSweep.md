# Every uniform budget from one histogram

[SnapshotPath](../RCompress/Formats/Brotli/Segmentation/SnapshotPath.lean) starts with all requests missing and no storage. For each index read its total frequency, count the rows covering it and update the preceding bill. Append the new bill to the ordered array. The proof by prefix length guarantees exact readback at every limit, including zero and the final candidate.

For N requests the model charges N histogram visits, K reads of that histogram and 28K row tests. It materializes K+1 bills and K counters, plus the enumeration of indices. Under constant-time field access this gives linear work in N+K. Width lookup examines a bounded prefix of the depth vector. The direct scheme visits (K+1)N requests. At the largest test these formulas give 65,536 visits plus 114,688 row tests versus 268,500,992 request tests. Arithmetic, allocation, array initialization and page construction remain separate costs.

[MGSweepStudy](../Experiments/MGSweepStudy.lean) compares every candidate on the smaller inputs and periodic plus final samples on the two largest ones. The operation counts in [MGSweep](Data/MGSweep.csv) are analytic projections. The equalities in Lean apply to all indices. Reproduce with `lake exe BrotliCapStudy MGSweep | cmp - Research/Data/MGSweep.csv`.
