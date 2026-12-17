# Boundary detection as a bounded countdown

[SkipCounter](../RCompress/Formats/Brotli/Segmentation/SkipCounter.lean) models the boundary part of [Brotli dictionary transforms](https://www.rfc-editor.org/rfc/rfc7932.html#section-8) and [Shared Brotli shifts](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.1.1). Ferment has three possible states and Shift four. At the beginning of a unit, an octet can reserve one to four positions including itself. All previously reserved positions consume the outstanding debt independently of their byte value.

The scalar reference walks every byte. A chunk may start inside a group. Assuming a fresh start at each chunk can treat a follower as a leader. This counter alone does not retain partially decoded payload bytes.

[MBMoveStudy](../Experiments/MBMoveStudy.lean) records the checks in [MBMove](Data/MBMove.csv). Reproduce with `lake exe BrotliCountersStudy MBMove | cmp - Research/Data/MBMove.csv`.
