# Recovering the code by subtracting the origin

[RelativeCodes](../RCompress/Formats/Zstd/Huffman/Pairs/RelativeCodes.lean) specializes the canonical assignment itself. At depth four the available space is filled, so the first numeral is zero. Counting earlier nonzero widths gives x−a. Adding the origin recovers the byte, with a proof that the sum fits in eight bits.

A forward implementation may collect extrema while scanning literals and then subtract one constant across all lanes. Membership is a precondition. An unguarded subtraction would turn unsupported bytes into plausible codes. At decode time all sixteen possible nibbles are valid. This total inverse is the reason later checks can skip interior bytes.

[KLCodeStudy](../KLCodeStudy.lean) compares the specialized ordinals and absent words with the general code in [KLCode](Data/KLCode.csv). Reproduce with `lake exe KLCodeStudy | cmp - Research/Data/KLCode.csv`.
