# When precomputing flags saves builds

[MaskBudget](../RCompress/Formats/Brotli/Segmentation/MaskBudget.lean) takes a trace of resolved whole-word rewrites for one dictionary page. Each request carries base length and within-row word index. Initializing S slots costs S paired mask constructions. Out of N requests H hit, leaving N minus H dynamic constructions. Thus total builds are S + N − H. The price calculation predicts hits from row depths and indices alone. The proof links this formula to the actual prepared page reads.

The model counts calls to the paired builder equally across lengths. It excludes transform execution, byte copies, hit latency, table reads, cache line effects, and the alternative of computing only one channel on a miss. The comparison at zero uses the same paired builder as the cached implementation. Slots convert to eight logical bytes each. Keep these assumptions when interpreting the curve.

[MGPriceStudy](../Experiments/MGPriceStudy.lean) records counts at fourteen caps for seven isolated request traces in [MGPrice](Data/MGPrice.csv). These include the empty trace, one and two full traversals, repeated row starts and ends, a periodic sparse trace and four concentrated addresses. A prefix policy strongly favors particular index distributions. Reproduce with `lake exe BrotliCapStudy MGPrice | cmp - Research/Data/MGPrice.csv`.
