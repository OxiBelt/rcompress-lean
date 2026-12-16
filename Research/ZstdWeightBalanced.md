# The exact cost of a balanced binary fallback

[BinaryTables](../RCompress/Formats/Zstd/Huffman/Alternating/BinaryTables.lean) uses a table in which every inverse interval charges one bit. The explicit sequence has a+15 entries. The last two are terminal, leaving a+13 updates and ten state bits. Finishing the reversed bitstream adds a marker and rounds. Two count bytes and a tag give the stated price.

The upper bound of 36 bytes fits comfortably below the compressed size cap. The formula generalizes across origins but the particular table is a poor model of a long zero prefix. A selector can avoid materializing this fallback when a cheaper certified candidate exists.

[KMBinaryStudy](../KMBinaryStudy.lean) records the balanced and searched prices in [KMBinary](Data/KMBinary.csv). Reproduce with `lake exe KMBinaryStudy | cmp - Research/Data/KMBinary.csv`.
