# Connect counter effects to exact length layers

[ExactTraceSet](../RCompress/Formats/Brotli/Segmentation/ExactTraceSet.lean) folds one-byte prepends over a trace ending in the identity function. Its correctness comes from packed composition and the counter range bound. This construction avoids a circular definition of reachability by the enumeration result.

[MBReachStudy](../Experiments/MBReachStudy.lean) records the actual masks as well as counts in [MBReach](Data/MBReach.csv). A candidate period must repeat a mask. Repeated population sizes alone could conceal changing membership. Reproduce with `lake exe BrotliCountersStudy MBReach | cmp - Research/Data/MBReach.csv`.
