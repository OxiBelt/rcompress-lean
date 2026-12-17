# The earliest matching transform in one logical lookup

[ResidueDirectory](../RCompress/Formats/Shared/Search/ResidueDirectory.lean) constructs the inverted relation once for a transform class. For a source word and desired core, evaluate its family constraint and read that one packed cell. Every stored rank is the minimum of the fields satisfying precisely that constraint. A miss excludes the entire class for that word.

The logical lookup charge excludes the scan to compute the mask. For fixed operations only the unrestricted cell can ever be requested successfully. Such classes can be specialized further. [LWIndexStudy](../Experiments/LWIndexStudy.lean) also verifies reversed rank order and multiple matching aliases in [LWIndex](Data/LWIndex.csv). Reproduce with `lake exe BrotliSearchStudy LWIndex | cmp - Research/Data/LWIndex.csv`.
