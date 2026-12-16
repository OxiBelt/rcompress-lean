# All direct-weight spellings at one price

[DirectBoundary](../RCompress/Formats/Zstd/Huffman/Alternating/DirectBoundary.lean) specifies the length byte, number of data bytes and the prefix of the unpacked nibbles used by the decoder. The unused low half of a final odd byte is unconstrained. The canonical direct writer is one witness.

A future reader must take exactly the declared number of nibbles and leave subsequent bytes for the literal data. These checks characterize weight-field syntax. The inferred tree still has to pass the separate completeness test.

[KMDirectStudy](../KMDirectStudy.lean) varies the last nibble with an unread suffix in [KMDirect](Data/KMDirect.csv). Reproduce with `lake exe KMDirectStudy | cmp - Research/Data/KMDirect.csv`.
