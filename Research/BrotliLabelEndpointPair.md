# Fusing the directory dependency

[EndpointPair](../RCompress/Formats/Brotli/Snapshots/Pages/EndpointPair.lean) reads the first endpoint alone when j is zero. For positive page numbers, combine endpoints j−1 and j and separate them by radix. The first determines the scaled start and the difference determines the field width. The complete lookup guards the original count, so no endpoint beyond the table is needed.

The abstraction uses a single contiguous window for both fields. It does not promise one native load. When the window spans a cache line or lies near a page boundary, the appropriate approach depends on the target architecture. No hardware assumption enters the equality proof.

[MLTogetherStudy](../Experiments/MLTogetherStudy.lean) compares all merged headers and checks both readers against every standard ordinal ordered by mask frequency. The cumulative table sizes and logical checks appear in [MLTogether](Data/MLTogether.csv). Reproduce with `lake exe LabelEndpointsStudy MLTogether | cmp - Research/Data/MLTogether.csv`.
