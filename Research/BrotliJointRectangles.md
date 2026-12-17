# Cartesian products inside a mixed-radix state mask

[StateRectangle](../RCompress/Formats/Brotli/Segmentation/StateRectangle.lean) packs a complete Ferment row once and shifts it by 27 times each compatible Shift code. The proof uses division and remainder to show that membership cannot leak into a neighboring row.

A completely unrestricted product of independently reachable sets includes impossible pairs. The rectangle operation provides a convenient way to specify the subregions where arbitrary pairing really is justified.

[MCRectStudy](../Experiments/MCRectStudy.lean) records the checks in [MCRect](Data/MCRect.csv). Reproduce with `lake exe BrotliPhasesStudy MCRect | cmp - Research/Data/MCRect.csv`.
