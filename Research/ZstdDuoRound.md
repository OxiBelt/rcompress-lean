# A one-byte spread for all legal terminal choices

[DuoMinimum](../RCompress/Formats/Zstd/Huffman/Alternating/DuoMinimum.lean) charges two fixed-width initial states, the alternating update bits, and the reverse end marker. Competing encodings for a fixed table have the same state widths. With log at most six, the directed gap adds at most seven update bits. Rounding can therefore cross at most one byte boundary.

That last byte can decide whether an entire description fits the compressed header limit. Rounding both prices before applying the bit inequality would lose this connection. Do not discard a table on the strength of an arbitrary terminal spelling.

[KMMinStudy](../KMMinStudy.lean) preserves the shortest and a longest complete payload per row in decimal in [KMMin](Data/KMMin.csv). Reproduce with `lake exe KMMinStudy | cmp - Research/Data/KMMin.csv`.
