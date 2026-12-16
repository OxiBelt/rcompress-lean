# How much does a single cutoff lose

## An oracle for position-specific selection

Charge a unit for a price probe and F for opening the merge
after screening. The [trace buckets](ZstdPendingPolicy.md)
summarize both alternatives. Select the cheaper one at each
horizon, preferring the later cutoff on a tie. The mandatory
merge at 73 and above still applies.

[PendingOptimum](../RCompress/Formats/Zstd/Joint/PendingOptimum.lean) proves this is a global optimum among arbitrary functions
from horizon to cutoff on the given trace. Lookup recovers
the exact chosen action because the diagnostic table has unique
positions. Every trained or untrained policy gives the same
solver result. Thus selecting a policy cannot change the
pruning order or feed back into its logical comparison trace.
The implemented oracle uses a linear lookup. For a future
implementation store a choice bit per horizon or pretrain a
coarse policy. Charge the lookup and training separately.

## Is a scalar threshold adequate?

[ZFitStudy](../ZFitStudy.lean) checks all 74 canonical actions at every horizon and
compares the sum of independently minimized row costs with the
chosen policy. All executions equal the full-scan baseline.
For F in {0,1,2,4,8,16,32,64} there are 24 strict improvements
out of 96 cases. The largest is 13,277 to 13,133 for 89 bytes
at width eight and F = 16. The other 72 ties are useful evidence
for keeping a cheaper scalar control in contention.
Reproduce [ZFit](Data/ZFit.csv) with `lake exe ZFitStudy | cmp - Research/Data/ZFit.csv`.

This is a trace-dependent lower bound within a two-action
family under an additive tariff. It grants perfect knowledge
of that input. No inference about generalization, sorting cost,
cycle time or memory contention follows.
