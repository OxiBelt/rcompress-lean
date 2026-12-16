# Use sparse selection in the deterministic frame planner

## Preserve the existing output contract

Use the [grouped ring](WaveGroupedRing.md) to prepare
the same root as the history-independent planner.
Then settle and emit as before. [GroupedPlanner](../RCompress/Formats/Zstd/Reverse/GroupedPlanner.lean) proves equality
of the actual lists before and after block selection.
Tie handling is preserved even when the key sends
unrelated labels to the same bucket.

For the executable experiment choose the complete
state projection and a cutoff of 16 proposals. The
cutoff is a test parameter. Equality is independent of
its value. An optimized implementation must still
respect the same local comparison and survivor order.

[HFastStudy](../HFastStudy.lean) extends the original credit checks through
lengths 22 and 28. The new [HFast](Data/HFast.csv) matches the ledger
from the ungrouped Lean solver at all 20 requests. Its
32 frame choices pass 256 credit checks. Reproduce
with `lake exe HFastStudy | cmp - Research/Data/HFast.csv`. No hardware timing or memory speed claim
follows from agreement of these results.
