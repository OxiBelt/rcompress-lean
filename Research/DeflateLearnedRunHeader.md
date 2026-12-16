# Construct an eight-price run family

Choose a one-byte execution history budget and distance-one
copies of length ten. Make the only enabled length symbol cost
eight bits and the single distance symbol cost one. A literal
zero costs one bit. These charges produce exactly one bit of
saving per copy. Moving unused literal leaves changes the header
alignment without changing the prices of the relevant tokens.

[LearnedRunHeader](../RCompress/Formats/Deflate/Learned/LearnedRunHeader.lean) validates the two full wire headers under the complete-tree
rule and the one-bit distance convention in
[RFC 1951 §3.2.7](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7).
The preset family starts with one zero and outputs 70 zeros.
The ordinary family outputs 71 zeros, including the seed. Both
leave 70 bytes for the seven possible copies. The experiments
initially choose an abstract width equal to the output length.

[JLongSeedStudy](../JLongSeedStudy.lean) checks the default writer on these specific books and
the proposed 16 blocks. Reproduce [JLongSeed](Data/JLongSeed.csv) with `lake exe JLongSeedStudy | cmp - Research/Data/JLongSeed.csv`. The two
books are deliberate witnesses to a property of supported
pricing. More compact encodings under other headers or block
types remain possible.
