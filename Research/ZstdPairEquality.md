# Full reader equality on malformed payloads

[StreamInversion](../RCompress/Formats/Zstd/Huffman/Pairs/StreamInversion.lean) uses canonical inversion for one direction and the general stream relation for the other. This proves equality with the established reader over the entire input domain. It rules out shorter, longer and incorrectly terminated payloads without assuming an encoder produced them.

A port can use one branch on the book and route supported cases to pair expansion. Preserve the declared symbol count, the enclosing byte slice and the exact end-marker semantics. The usual checksum and state transitions still follow the successful read.

[KLDecodeStudy](../KLDecodeStudy.lean) compares both readers directly in [KLDecode](Data/KLDecode.csv). Reproduce with `lake exe KLDecodeStudy | cmp - Research/Data/KLDecode.csv`.
