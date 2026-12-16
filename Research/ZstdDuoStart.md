# The two terminal cells of a weight stream

[LowestStates](../RCompress/Formats/Zstd/Huffman/Alternating/LowestStates.lean) works backwards through the independently defined two-state decoding trace for Huffman weights in [RFC 8878 §4.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-4.2.1). The final two symbols can be handled together. For each, pick the first physical cell in the ordered source list. That choice minimizes the state number independently of the other symbol.

The two-terminal base case is important. A one-state proof alone would not account for the pending second cell, and the stop rule must remain valid when other transitions have zero width. A table-specific port needs the ordered source lists as well as the counts.

[KMFirstStudy](../KMFirstStudy.lean) records state counts, first positions, interval widths and zero-width counts in [KMFirst](Data/KMFirst.csv). Reproduce with `lake exe KMFirstStudy | cmp - Research/Data/KMFirst.csv`.
