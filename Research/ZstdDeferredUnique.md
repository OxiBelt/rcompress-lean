# Certify distinct compact entries

## Why the list length counts states

[DeferredUnique](../RCompress/Formats/Zstd/Reverse/DeferredUnique.lean) proves that a flattened family of lists is
duplicate-free when every member recovers its own
outer index and the inner lists are themselves unique.
Apply this to the three distance fields of the
[catalog](ZstdDeferredCatalog.md). Flag products are
checked independently and the constructors separate
different lengths.

This converts the [count formula](ZstdDeferredCount.md)
into the number of distinct patterns for an alphabet
without repeated entries. The statement does not
depend on their order or on contiguity.

[UUniqueStudy](../UUniqueStudy.lean) includes sparse distances up to 131,071 and
compares each enumeration with its reversal. A failed
variant deliberately uses the alphabet 7, 7, 3.
Erasing a selected distance still leaves an equal copy,
so the generation count 253 exceeds the 129 different
packed values. Reproduce [UUnique](Data/UUnique.csv) with `lake exe UUniqueStudy | cmp - Research/Data/UUnique.csv`. Deduplicate
an arbitrary workload alphabet before using the formula
to count distinguishable states.
