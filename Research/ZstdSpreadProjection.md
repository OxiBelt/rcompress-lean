# Project the spread before constructing the table

[ObservedProjection](../RCompress/Formats/Zstd/Huffman/Reduction/ObservedProjection.lean) maps zero and one to themselves and every higher symbol to a common value two. For a hidden tail of mass m with r reserved values, the projected regular tickets consist of m−r copies of two and the reserved tickets of r copies. The labels of the hidden symbols no longer matter.

Keep the accuracy and both signed head counts fixed. The two projected ticket lists give exactly the information needed by the deterministic spread. This proof would be invalid for a payload that actually decodes a higher symbol.

[KOMapStudy](../KOMapStudy.lean) records both projected equality and full-placement differences in [KOMap](Data/KOMap.csv). Reproduce with `lake exe KOMapStudy | cmp - Research/Data/KOMap.csv`.
