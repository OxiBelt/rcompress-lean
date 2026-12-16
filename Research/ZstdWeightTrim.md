# Deleting the leading weight without increasing bytes

[DropSymbol](../RCompress/Formats/Zstd/Huffman/Reduction/DropSymbol.lean) inverts the leading update of a two-state trace. The suffix begins with the remaining state and the reached state. Both still fit the original fixed state widths. Re-emit these states with the suffix update bits. Dropping an update cannot increase the rounded payload.

For direct fields, dropping an entry preserves nibble eligibility and cannot increase the rounded direct size. This proves a monotone transformation on weight fields. The shorter list need not define a complete book in general. The next argument uses a family where it does.

[KOCutStudy](../KOCutStudy.lean) records adjacent supported prices and any violations in [KOCut](Data/KOCut.csv). Reproduce with `lake exe KOCutStudy | cmp - Research/Data/KOCut.csv`.
