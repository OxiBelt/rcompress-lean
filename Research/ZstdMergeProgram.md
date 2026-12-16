# Preserve the complete decoder plan set

## Reuse the operations verbatim

For a byte at local index i a periodic shortcut may
walk q steps inside a match if qd ≤ i. The final read
distance (q+1)d must also fit the same history cap.
After a merge the first copy is unchanged. The index
of every byte of the second increases by the first
length. Both inequalities still hold for the original
operation.

[MergeProgram](../RCompress/Formats/Zstd/Reverse/MergeProgram.lean) lifts this observation through the
[coalescing relation](ZstdMergeCopies.md). The required
distance is unchanged. Schedule legality depends on
the operations, so the inclusion works for any mode
menu. Combining expansion preservation and the proved
direct scheduler gives the inequality on minimum issue
counts for positive width.

## The inclusion can be strict

[UPlanStudy](../UPlanStudy.lean) enumerates rebased schedules for two copies
from an existing history. Workloads vary length,
distance, cap and width. Within each request duplicates
are removed. The total rises from 3,090 to 3,442.
There are 32 strict schedule-set increases and eight
strict issue reductions. At distance four with two
length-four copies, cap eight and width eight, the
minimum falls from two issues to one. Reproduce [UPlan](Data/UPlan.csv)
with `lake exe UPlanStudy | cmp - Research/Data/UPlan.csv`.

This result allows a future decoder planner to retain
an existing execution plan or recompute after merging.
It excludes entropy and dispatch overhead. A decrease
in issue count alone gives no wall-clock guarantee.
