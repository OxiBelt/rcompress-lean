# Minimality against actual block spellings

[FrameCost](../RCompress/Formats/Zstd/Templates/Schedule/FrameCost.lean) specifies the competing encodings using the plain grammar and valid paired writers with the correct last flags and tree state. This includes choosing raw on a constant run and resending a book that is already installed. The price projection uses the optimal plain choice, injectivity of book identification and the fact that gratuitous retransmission cannot help.

The comparison fixes the unknown-size frame header, chunk boundaries, no sequences, no dictionary and no checksum. It admits the compact book writer and its chosen lane policy. Other complete Zstandard frames, other cuts and other Huffman trees need a larger competitor relation.

[KQMatchStudy](../KQMatchStudy.lean) scans all 241 origins directly at each decision in its small enumerator. It compares the serialized alternatives with the selected bytes, without using the optimized eligibility interval or candidate pruning. [KQMatch](Data/KQMatch.csv) counts ties and savings. Reproduce with `lake exe KQMatchStudy | cmp - Research/Data/KQMatch.csv`.
