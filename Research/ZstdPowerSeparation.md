# Saving at least 2,299 bytes over 241 book descriptions

[DyadicSeparation](../RCompress/Formats/Zstd/Huffman/Reduction/DyadicSeparation.lean) compares the certified band cap with the exact power lower bound. Each pointwise difference is a certified saving. The finite arithmetic over all 241 positions is kernel checked. The results apply to one fresh header per origin, with unchanged literal codes and payloads.

At the high end, the baseline costs 36 bytes while the compact writer needs at most fourteen. The opportunity comes from the long zero prefix of the weight sequence. It disappears on a reused book, and materializing the table can cost more encoder work. Reevaluate the full-frame tradeoff for the workload.

[KOSeparationStudy](../KOSeparationStudy.lean) exports both the guaranteed and realized reduction at each origin in [KOSeparation](Data/KOSeparation.csv). Reproduce with `lake exe KOSeparationStudy | cmp - Research/Data/KOSeparation.csv`.
