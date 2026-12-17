# The active fragments visit every address exactly once

[ReadMinimum](../RCompress/Formats/Brotli/Segmentation/ReadMinimum.lean) assigns a contiguous interval to each active leader and nothing to a follower. The first interval consumes the entire unit. Every later interval is translated by precisely that length. Equality with the ordered source range proves coverage and nonoverlap together.

The minimum assumes an implementation that must read every source position in its fragment stage. It does not include boundary discovery and does not bind an implementation that already has the input bytes available or can reuse an untouched region.

[MEMinStudy](../Experiments/MEMinStudy.lean) records the checks in [MEMin](Data/MEMin.csv). Reproduce with `lake exe BrotliFragmentsStudy MEMin | cmp - Research/Data/MEMin.csv`.
