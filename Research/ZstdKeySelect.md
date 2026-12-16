# Reject by byte planes in any complete order

## Intersection without decoding

For a query key, inspect one [byte column](ZstdKeyColumns.md)
at a time. Keep the input indices whose byte matches.
[KeySelect](../RCompress/Formats/Zstd/Joint/KeySelect.lean) proves that the result is an ordered subsequence
equal to direct word comparisons whenever every byte
plane occurs. This includes repeated indices and absent
rows. A plane can also be repeated without changing the
logical answer, though it may add cost.

To obtain equality of actual coding states, use keys
generated under the same group width and shared row
position. That step uses [the packed identity](ZstdPackedPosition.md).
Four low bytes alone cannot establish equality. The
machine-checked counterexample uses zero and 2³².

## Controls

[ZKeysSelectStudy](../ZKeysSelectStudy.lean) uses four orders including a repeated byte plane,
and checks two unavailable indices and two repeated ones.
At 63 records and 66 queries the full test keeps 65
indices. The four-plane approximation adds 1,009 false
positives. Reproduce [ZKeysSelect](Data/ZKeysSelect.csv) with `lake exe ZKeysSelectStudy | cmp - Research/Data/ZKeysSelect.csv`.

A future search can defer upper columns on inactive lanes.
The work of identifying and compacting those lanes still
needs accounting, as does the distribution of the query
bytes. Reordering has no logical effect on the survivors.
