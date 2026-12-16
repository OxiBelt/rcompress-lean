# A compact writer with unconditional readback and upper bounds

[EightTables](../RCompress/Formats/Zstd/Huffman/Reduction/EightTables.lean) selects the distribution once from the [endpoint table](ZstdEightBands.md), then renders the field. A successful endpoint quote and fixed-table inheritance rule out failure of the selected method. The fallback empty list is unreachable. The full oracle price is a lower bound on this valid writer.

A future encoder can keep the eight normalized tables, precompute the headers offline, or trade a little work for smaller storage by encoding the leading zeros on request. Only the dispatch and length guarantees are established here. A later proof pins down the exact band price without assuming unrestricted optimality.

[KOEightStudy](../KOEightStudy.lean) checks readback of the selected method and four following bytes in [KOEight](Data/KOEight.csv). Reproduce with `lake exe KOEightStudy | cmp - Research/Data/KOEight.csv`.
