# Pricing one inverse transition by rank

[PriceCursor](../RCompress/Formats/Zstd/Huffman/Alternating/PriceCursor.lean) maps a successor to the rank of the interval covering it, indexes the physical source-state vector and reads the span width. This needs a prepared per-symbol partition and an addressable source-state row. It avoids constructing the low bits of the successor for price-only queries.

For a backward move, look up the right state, move the former left state into the right slot and install the predecessor on the left. Add its width to the bill. A missing predecessor must fail. A width of zero is a legal update that still advances the input symbol count.

[KMPriceStudy](../KMPriceStudy.lean) retains boundary and zero-width counts by distribution in [KMPrice](Data/KMPrice.csv). Reproduce with `lake exe KMPriceStudy | cmp - Research/Data/KMPrice.csv`.
