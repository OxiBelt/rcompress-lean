# A tight storage bound with one byte of prior context

[BoundaryWitness](../RCompress/Formats/Brotli/Segmentation/BoundaryWitness.lean) reconstructs a table from each hypothetical message's complete set of answers. The number of available messages must cover the exact table census. One preceding octet can realize every admissible incoming counter, so this premise does not depend on injecting arbitrary unreachable states.

The lower bound assumes no access to the discarded chunk and exact deterministic outgoing counters. It says nothing about approximations or schemes that revisit the input. [MBWitnessStudy](../Experiments/MBWitnessStudy.lean) lists the minimal bit counts and concrete failures of simple truncation in [MBWitness](Data/MBWitness.csv). Reproduce with `lake exe BrotliCountersStudy MBWitness | cmp - Research/Data/MBWitness.csv`.
