# Stable choice at score ties

[StableMaximum](../RCompress/Formats/Brotli/Snapshots/Order/StableMaximum.lean) transports the maximum through a local agreement condition. Values outside the current set need not be meaningful. The proof uses the same ordered list at every comparison, including at equal scores. This is stronger than equality of maximum values and is needed for byte-identical labels across implementations.

An alternative tie policy can still be optimal. It can change subsequent data layout and the immutable metadata produced at compilation time. Preserve ascending candidate order and the current maximum's tie policy when reproducing the exact vectors.

[MMEqualStudy](../Experiments/MMEqualStudy.lean) enumerates all price assignments from three levels through nine choices and changes unused prices deliberately. It records the tie count and changes after reversing the scan in [MMEqual](Data/MMEqual.csv). Reproduce with `lake exe OrderLinksStudy MMEqual | cmp - Research/Data/MMEqual.csv`.
