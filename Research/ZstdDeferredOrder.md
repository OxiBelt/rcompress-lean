# Order the unresolved introductions

## Ordering by inclusion

Require that every later record remembers the target
of each earlier record, and also all prior distances
of that record. The earlier target is absent from its
own prior list. Consequently inclusion is strict.
With at most two distinct prior distances, levels can
only increase through zero, one and two.

[DeferredOrder](../RCompress/Formats/Zstd/Reverse/DeferredOrder.lean) proves the bound of three and absence of
duplicate targets. It proves that [surviving entries](ZstdDeferredRelease.md)
stay ordered when both acquire the same additional
distance. A newly introduced record belongs first
because all survivors now remember its target.

## Evidence and scope

[UOrderStudy](../UOrderStudy.lean) enumerates ordered pairs over alphabets from
one through seven. At size seven it checks 882 pairs
under every distance update. Both entries survive
1,050 updates and none reverse order. Reproduce [UOrder](Data/UOrder.csv)
with `lake exe UOrderStudy | cmp - Research/Data/UOrder.csv`. This is a conditional bound on any ordered
list. An implementation also has to preserve order
starting at the empty ledger. Total parser memory can
depend on how many such lists are live at once.
