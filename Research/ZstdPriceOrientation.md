# Isolate the price-sensitive orientation case

## Separate two observations

The [56-bit lower bound](ZstdDeferredMinimum.md) asks
for exact reconstruction of the entire pending list.
For choosing an optimal path, preserve the total charge
under every earlier history instead. This is a coarser
observation. It still has to account for every
zero-literal rule.

For two known distinct predecessors a and b and a
different target c, moving both onto the incoming
anchor leaves its third slot invariant under exchanging
a and b. Values two and three have identical tariffs.
Thus the price is that of value two if the remaining
third slot is c or if zero literals and c+1 = a allow
the shifted value three. In all other cases charge
the explicit value c+3. Here a denotes the more
recent predecessor.

[PriceOrientation](../RCompress/Formats/Zstd/Reverse/PriceOrientation.lean) proves the formula, including duplicates in the
incoming triple. The exceptional shift explains the
failure of unconditional orientation truncation. [IThirdStudy](../IThirdStudy.lean)
varies all distinct triples over alphabets through eight,
two literal modes, terminal status and five histories.
Reproduce [IThird](Data/IThird.csv) with `lake exe IThirdStudy | cmp - Research/Data/IThird.csv`. An orientation-sensitive
charge cannot simply be dropped from the comparison.
