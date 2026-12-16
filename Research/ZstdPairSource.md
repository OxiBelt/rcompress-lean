# Writing from forward input into descending output addresses

[LiteralStream](../RCompress/Formats/Zstd/Huffman/Pairs/LiteralStream.lean) consumes a possible odd leading symbol first. For even n place 1 at destination index n/2. For odd n place 16 plus the first offset there. Consume the remaining source in pairs (x,y) and prepend the byte whose low nibble is the offset of y and whose high nibble is the offset of x.

A port with known n can reserve floor(n/2)+1 bytes and fill toward index zero. The Lean list writer uses a length test and list construction. The proof eliminates the reversed source list, without assuming constant-time list length or proving a native allocation count. Unknown lengths require buffering or a prior size pass.

[KLEncodeStudy](../KLEncodeStudy.lean) checks physical equality and marker position in [KLEncode](Data/KLEncode.csv). Reproduce with `lake exe KLEncodeStudy | cmp - Research/Data/KLEncode.csv`.
