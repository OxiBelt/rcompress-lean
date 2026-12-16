# Merge shifted limits in one pass

## Remove repeated probes without sorting the union

[PendingMerge](../RCompress/Formats/Zstd/Joint/PendingMerge.lean) checks the fixed order of the 36 literal limits in the
kernel. Saturating the shift leaves that order weakly increasing.
Merge the two streams. Starting with the already emitted origin,
retain a limit only when it exceeds the last emitted one.
Induction proves exact membership and strict order. Filtering
above the prefix horizon preserves both properties and the
73-slot upper bound.

For B bands the two consumed streams have length at most 2B.
The merge takes linear list operations and the subsequent
coalescing pass has the same bound. This prototype allocates
intermediate lists. To stream the same order, track one cursor
per operand, one previous point and the horizon. Stop at the
first failed comparison or above the horizon. Scheduling
the cursors this way remains a separate refinement.

## Check against sorting

[ZMergeStudy](../ZMergeStudy.lean) checks 128 shifted cases against sorting and then
erasing duplicates. The grid includes final and nonfinal
charges, long runs, saturation and a disallowed wire length
as a totality control. Across all cases the original 6,444
candidate entries become 2,094. Visits through the first
failure fall from 5,974 to 1,954. The [counterexample](ZstdPendingHybrid.md)
with counts 65,535 and zero, horizon 73, now fails in two.

Reproduce [ZMerge](Data/ZMerge.csv) with `lake exe ZMergeStudy | cmp - Research/Data/ZMerge.csv`. A reduction in visits alone
does not pay for building the streams on short prefixes.
