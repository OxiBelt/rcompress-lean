# Bound the complete reverse offset scan

## Charge every live record

[DeferredBound](../RCompress/Formats/Zstd/Reverse/DeferredBound.lean) combines the [ordered scan](ZstdDeferredLedger.md)
with the [three-level bound](ZstdDeferredOrder.md). The
right fold starts empty and preserves the invariant on
every token. Introducing a copy always creates a new
unresolved record. Therefore list emptiness suffices
to choose the distinct last-command price at insertion.

For n tokens, count the length of the prior pending
list on each update. Adding the length of the final
list charges the closing evaluation. This sum is at
most 3n. Excluding closure gives at most three times
max(n−1,0). The model excludes per-token fixed work,
the arbitrary-precision cost counter, output storage,
and the number of distinct parser states.

## A workload ladder

[UBoundStudy](../UBoundStudy.lean) checks literal-only input, a repeated distance,
two- and three-distance cycles and a mixed input.
For 4,096 tokens the first four use respectively zero,
4,096, 8,191 and 12,285 entry visits including closure.
Reproduce [UBound](Data/UBound.csv) with `lake exe UBoundStudy | cmp - Research/Data/UBound.csv`. They are syntactic ledgers.
The same bounds also apply to legal parses without
assuming any source distribution.
