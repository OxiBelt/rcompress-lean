# Normalize the third price and pay forced shifts

## Pay or normalize

A [shifted exception](ZstdPriceOrientation.md) fixes
the third charge to that of value two. Pay it now
and retain a two-entry pattern whose second record
is nonterminal. In every other case choose the same
orientation and a positive-literal flag for the third
entry. Its order-independent test on the remaining
third slot still yields the same charge.

[PriceQuotient](../RCompress/Formats/Zstd/Reverse/PriceQuotient.lean) proves validity, target inclusion, preservation
of list emptiness and equality of the old price with
the sum of the new payment and the residual price.
The latter equality holds for every incoming triple
and pending literal count. The residual pattern no
longer identifies the original list. Use the original
tokens to reconstruct actual commands.

[IPayStudy](../IPayStudy.lean) checks all patterns over zero through seven
distances under ten boundary conditions. At seven
distances the reduction changes 5,040 of 7,085 records,
including 480 that pay immediately. Reproduce [IPay](Data/IPay.csv)
with `lake exe IPayStudy | cmp - Research/Data/IPay.csv`. The distinct residual count excludes
the accumulated scalar price, which remains part of
the optimization objective.
