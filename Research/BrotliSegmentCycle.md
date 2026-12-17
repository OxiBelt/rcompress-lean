# From finite reachability to arbitrary input length

[StableLayer](../RCompress/Formats/Brotli/Segmentation/StableLayer.lean) reduces the remaining length modulo the verified cycle. For a start s and period p, the layer at s+k equals the layer at s+(k mod p). The cumulative proof maps each longer witness back to a representative strictly below s+p.

This argument exploits determinism of the whole-set transition. It permits many concrete byte strings for the same summarized state. The experiment in [MBRotate](Data/MBRotate.csv) from [MBRotateStudy](../Experiments/MBRotateStudy.lean) compares every bit of the generated sets. Reproduce with `lake exe BrotliCountersStudy MBRotate | cmp - Research/Data/MBRotate.csv`.
