# One tail per signed head and reservation count

[BinaryMenu](../RCompress/Formats/Zstd/Huffman/Reduction/BinaryMenu.lean) enumerates both accuracy logs and the signed counts x,y with y nonzero. Let n be the mass left after their absolute values. Consider r from zero to min(n,10). Compute the minimum insertion at that pair (n,r) and retain it only if it needs at most ten slots. Add the direct form separately.

This bound follows from the description's twelve slots and two fixed counts. The first count may vanish. The second must be live because the source contains weight one. A future generator may cache the selected tails across heads with the same residual mass, avoiding duplicate insertion searches.

[KOGenStudy](../KOGenStudy.lean) reports coverage, support and slot maxima by log and reservation count in [KOGen](Data/KOGen.csv). Reproduce with `lake exe KOGenStudy | cmp - Research/Data/KOGen.csv`.
