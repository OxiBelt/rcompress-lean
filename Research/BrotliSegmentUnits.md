# An isolated unit with explicit first-only control

[UnitFragment](../RCompress/Formats/Brotli/Segmentation/UnitFragment.lean) separates whether to apply a rewrite from how to discover the group. Only a complete active group is passed to the byte operation. For the first-only variant, stepping over even an inert group exhausts the first position.

Length preservation identifies output offsets with input offsets. Omissions and surrounding affixes stay outside this component. The proof covers both modes of Shift and Ferment with the same control logic.

[MDBodyStudy](../Experiments/MDBodyStudy.lean) records the checks in [MDBody](Data/MDBody.csv). Reproduce with `lake exe BrotliLanesStudy MDBody | cmp - Research/Data/MDBody.csv`.
