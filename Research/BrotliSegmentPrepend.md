# Specialize composition with one leading request

[PrependCode](../RCompress/Formats/Brotli/Segmentation/PrependCode.lean) separates the most significant digit by an exact packing equation. Drop that digit and multiply the remainder by the radix. The low position comes from the old outcome at x. The identity follows because all positive incoming counters simply decrement at the first byte.

A fixed-width implementation can specialize this case even when the general table composition is more costly. The count of collapsed images suggests early convergence of a state enumeration, which is verified separately.

[MBFirstStudy](../Experiments/MBFirstStudy.lean) records the checks in [MBFirst](Data/MBFirst.csv). Reproduce with `lake exe BrotliCountersStudy MBFirst | cmp - Research/Data/MBFirst.csv`.
