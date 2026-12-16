# The four-stream byte premium by residue

[StreamLayout](../RCompress/Formats/Zstd/Huffman/Pairs/StreamLayout.lean) uses c = ceil(n/4), d = n−3c and L(x) = floor(x/2)+1. All three little-endian jump fields must be L(c). The resulting size is 6+3L(c)+L(d). Relative to L(n), add seven bytes at residues 2 and 4 modulo eight, eight at 1 and 3, and nine otherwise. The 16-bit jump ceiling alone permits n up to 524,276, well above the block limit.

This is a payload comparison. A one-stream literal header may be unavailable at the requested size. Apply the header's separate field bounds and [verified erratum 7297](https://www.rfc-editor.org/errata/eid7297) before selecting a layout. See [RFC 8878 §3.1.1.3.1.6](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.1.6) for the stream partition.

[KLSizesStudy](../KLSizesStudy.lean) records residue summaries in [KLSizes](Data/KLSizes.csv). Reproduce with `lake exe KLSizesStudy | cmp - Research/Data/KLSizes.csv`.
