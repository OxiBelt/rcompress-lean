# Trained dynamic DEFLATE inside all three readers

[GrowthDynamic](../RCompress/Algorithms/Reservation/GrowthDynamic.lean) supplies the [trained writer](../RCompress/Formats/Deflate/TrainedWriter.lean) stream theorem as the body proof. The gzip case requires empty initial history. The zlib case uses the optional supplied history. The raw case accepts a trailing byte sequence and returns it exactly, even when the payload is bit-aligned with padding.

[NYDynamicStudy](../Experiments/NYDynamicStudy.lean) mixes distance-one copies and literals under three growth policies and three group widths in [NYDynamic](Data/NYDynamic.csv). The no-preset case starts with a literal and exercises a metadata-bearing gzip member. The preset cases check a body beginning with history-dependent copies. Reproduce with `lake exe ScheduledWrapStudy NYDynamic | cmp - Research/Data/NYDynamic.csv`.
