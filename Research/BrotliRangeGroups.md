# Eight-position range semantics

[GroupInterval](../RCompress/Formats/Brotli/Snapshots/Order/GroupInterval.lean) measures start and length in units of eight original ordinal positions. A group starting beyond the row has zero mask. This is the empty set. It differs from padding with label zero, which would introduce the first bit even when that label never occurred.

The initial array has ceil(L/8) entries. Every allowed page starts at a group boundary and every full page ends at one. The last group can be short. Using the same zero extension for long queries avoids reading outside the final group. Changes to the layout allowing arbitrary start positions would invalidate that alignment argument.

[MRRangeStudy](../Experiments/MRRangeStudy.lean) compares the definitions to range extraction from a single array and tests doubling and finite width in [MRRange](Data/MRRange.csv). Reproduce with `lake exe RangeMasksStudy MRRange | cmp - Research/Data/MRRange.csv`.
