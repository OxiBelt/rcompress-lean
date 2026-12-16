# Transporting the full two-state trace

[VisibleIndex](../RCompress/Formats/Zstd/Huffman/Reduction/VisibleIndex.lean) derives cell equality at a given symbol from its rank in the source vector. The layout assigns the same span at that rank. Thus the old cell, including its interval, appears at the same state number in the destination table. Induction transports the next-state edges as well as the stopping predicate.

Preserving just the decoded symbol at each state would leave future bit consumption unconstrained. Carrying the whole interval closes that gap. The proof requires cell equality only for symbols that the trace touches, allowing unrelated rows to change.

[KOEdgeStudy](../KOEdgeStudy.lean) counts unchanged observed cells separately from changes outside the visible alphabet in [KOEdge](Data/KOEdge.csv). Reproduce with `lake exe KOEdgeStudy | cmp - Research/Data/KOEdge.csv`.
