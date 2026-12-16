# Bound scans by the smaller of spans and supported lengths

[SkylineRefreshCost](../RCompress/Formats/Deflate/Learned/SkylineRefreshCost.lean) counts insertion attempts using the verified calendar,
then combines the local credit invariant with the bound of one
possible refresh per enabled length. Each such length emits at
most the number of active slots. There are at most 256 allowed
lengths from three through 258.

[JSkyBudgetStudy](../JSkyBudgetStudy.lean) deliberately supplies synthetic spans so endpoint order
can be varied independently of source bytes. The counterexample
with an update at every active length meets both upper bounds.
Reproduce [JSkyBudget](Data/JSkyBudget.csv) with `lake exe JSkyBudgetStudy | cmp - Research/Data/JSkyBudget.csv`. The extra cache state and change
test need to be charged even when all lengths refresh.

These examples test the activation procedure on its abstract
input domain. The physical solver proof separately establishes
which spans its graph emits. The bound includes no estimate
for the downstream number of suffix labels.
