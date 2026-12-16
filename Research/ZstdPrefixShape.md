# Which triples can be a closed prefix

## Replace the Cartesian assumption

For prefix length i let l count all literal tokens, c the
copies and p the trailing literal run since the final copy.
If c=0 the triple must be (i,0,i). Otherwise c>0, p<l and
l+3c ≤ i. In particular a nonempty copy must have an
earlier byte available. This uses empty initial history.

[PrefixShape](../RCompress/Formats/Zstd/Joint/PrefixShape.lean) proves these constraints by stepping the three counters
forward through the declarative expansion. It checks the
first two counters against the independent pool and sequence
count and the last against scanning backward through the
token stream. The direct interpretation requires linear
token work and constant counter storage under a unit-cost
integer model.

## Finite check

[ZTotalsStudy](../ZTotalsStudy.lean) enumerates all legal paths of an all-zero source
through eleven bytes. At eleven bytes it observes 55 triples
of the 576 admitted by [independent upper bounds](ZstdPriceContext.md).
Every triple obeying the stricter constraints occurs on this
grid. Reproduce [ZTotals](Data/ZTotals.csv) with `lake exe ZTotalsStudy | cmp - Research/Data/ZTotals.csv`.

The constraints are necessary for every source. Observing
them on a low-entropy input is motivation for an existence
proof across lengths, with no assumption that the same
triples are attainable on every fixed source.
