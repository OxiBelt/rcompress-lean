# Model one unpaid offset charge

## State of one pending request

Track its target distance, up to two
[distinct prior distances](ZstdDeferredPrior.md),
whether there are already intervening literals, and
whether the request is last. Applying the recorded
distances to the incoming anchor determines a triple
for this request. Charge the [predicted offset tariff](ZstdAnchorPrice.md)
at that triple with the correct terminal flag.

[DeferredEntry](../RCompress/Formats/Zstd/Reverse/DeferredEntry.lean) bounds every such fee between the cost of value
one and that of the explicit value. It proves inherited
literal counts matter only through the distinction
between zero and positive. If there is a known prior
copy, its boundary separates this request from any
earlier literal count. The full literal-length field
still belongs in the length-pricing state.

[UAtomStudy](../UAtomStudy.lean) varies histories, terminal status, known
distances and targets including 131,071. Only records
with no known predecessor and no intervening literal
show differences between zero and one inherited literal.
Counts one and 131,071 agree throughout. Reproduce
[UAtom](Data/UAtom.csv) with `lake exe UAtomStudy | cmp - Research/Data/UAtom.csv`.
