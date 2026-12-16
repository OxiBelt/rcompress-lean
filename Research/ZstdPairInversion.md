# A witness for every accepting pair stream

[PairValidity](../RCompress/Formats/Zstd/Huffman/Pairs/PairValidity.lean) inverts the terminal and recursive cases of the reader. The last byte cannot hide a second marker or extra padding. A recursive success determines its next two offsets by the two halves of the consumed byte. The inverse offset map gives a concrete source witness.

Round-tripping the writer alone would leave acceptance of extra strings unresolved. Preserve the exact residual byte test in any replacement. Treat the output count as part of the contract.

[KLSoundStudy](../KLSoundStudy.lean) enumerates short raw inputs without the writer, then re-encodes each success in [KLSound](Data/KLSound.csv). Reproduce with `lake exe KLSoundStudy | cmp - Research/Data/KLSound.csv`.
