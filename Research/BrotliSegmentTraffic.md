# An exact sum-of-squares law for private gathers

[UnitTraffic](../RCompress/Formats/Brotli/Segmentation/UnitTraffic.lean) shows every position of a group reads the same k-byte fragment, giving k². The later groups retain their charges after an index translation. The exact law covers the actual short final extent, including an inactive or unchanged result.

The metric excludes mask and width metadata, table creation and the later output shuffle. It measures duplication in the modeled accesses. Projection into actual load instructions or cache traffic needs separate evidence.

[MECostStudy](../Experiments/MECostStudy.lean) records the checks in [MECost](Data/MECost.csv). Reproduce with `lake exe BrotliFragmentsStudy MECost | cmp - Research/Data/MECost.csv`.
