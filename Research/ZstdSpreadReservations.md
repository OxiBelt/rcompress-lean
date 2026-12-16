# Why conserving only total mass fails

[SpreadProjection](../RCompress/Formats/Zstd/Huffman/Reduction/SpreadProjection.lean) proves the map and scatter equality even for a list of writes, then instantiates it at the three-way projection. Equality of the projected arrays suffices for all position queries on zero and one. Reserved cells are populated through a different path, so moving one unit of ordinary mass into a reserved cell can displace the active alphabet.

The experiment compares a no-reservation reference with every r through ten for the tested masses and both accuracies. Reordering a fixed number of reservations preserved the projection. Removing the count from a memoization key would mix incompatible layouts.

[KOSpreadStudy](../KOSpreadStudy.lean) preserves the number of changed visible slots for each comparison in [KOSpread](Data/KOSpread.csv). Reproduce with `lake exe KOSpreadStudy | cmp - Research/Data/KOSpread.csv`.
