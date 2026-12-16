# One byte decides single-stream payload validity

[LengthMarker](../RCompress/Formats/Zstd/Huffman/Pairs/LengthMarker.lean) factors validation into two operations for an already recognized book and known n.

1. Require the supplied extent to equal floor(n/2)+1.
2. For even n compare the last byte with 1. For odd n compare its upper nibble with 1.

The first test also proves there is a last byte. All interior nibbles decode to live leaves. An exact recognizer must distinguish a valid last byte from zero with the same prefix, so omitting the last observation is unsound. The one-probe result assumes resident random access with length available. A streaming reader must still reach the end.

This is a validity test for the entropy payload. It neither reconstructs output nor validates an enclosing checksum. Reading one byte from an array is a different cost from traversing a list to its end.

[KLMarkerStudy](../KLMarkerStudy.lean) includes short and long slice controls and the maximum block size in [KLMarker](Data/KLMarker.csv). Reproduce with `lake exe KLMarkerStudy | cmp - Research/Data/KLMarker.csv`.
