# A universal update floor for power-of-two count tables

[DyadicFloor](../RCompress/Formats/Zstd/Huffman/Reduction/DyadicFloor.lean) takes the independent sparse rival relation from the earlier weight optimizer. Its normalized symbols may have zero, a reserved unit or a positive power-of-two count. Multiplicity prevents an observed symbol from occupying the entire table. An update interval therefore charges at least one bit in this family.

For N explicit weights there are N−2 nonterminal symbols. Adding two initial states, finishing and including the minimum two count bytes yields at least 2+floor((N+8)/8)+1 bytes before the length tag. General distributions can have zero-bit updates for a highly frequent symbol. The proof deliberately keeps the power-table assumption.

[KODyadicStudy](../KODyadicStudy.lean) records lower-bound gaps and unavailable positions in [KODyadic](Data/KODyadic.csv). Reproduce with `lake exe KODyadicStudy | cmp - Research/Data/KODyadic.csv`.
