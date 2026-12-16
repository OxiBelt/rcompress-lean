# Reverse each four-bit code before combining a pair

[NibblePack](../RCompress/Formats/Deflate/Coupled/NibblePack.lean) follows
[RFC 1951 §3.1.1](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.1.1).
Reverse the four bits of each index separately. Put the first
reversed value in the low half and the second in the high half.
The fused byte is reverse4(x) + 16 reverse4(y). Both extraction
functions apply the same involution. Splitting a fused byte and
joining any byte are inverse operations.

Reversing neither half works only when both four-bit patterns
are symmetric. [KNWriteStudy](../KNWriteStudy.lean) retains the naive value alongside the
correct one in [KNWrite](Data/KNWrite.csv) and verifies that the map occupies each
byte exactly once. A future vector shuffle would require its
own lane order and byte-order tests. Reproduce with `lake exe KNWriteStudy | cmp - Research/Data/KNWrite.csv`.
