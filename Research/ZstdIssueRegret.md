# A byte allowance at every issue budget

## Preserve the issue constraint

Let any complete variable-bit solver return witnesses for
the full admitted graph. Re-evaluate each witness by the
two stored section lengths. If the plain block is no larger,
use its direct issue plan instead. Also include that plain
choice explicitly.

For a given physical competitor, choose a variable-bit
representative with no larger bit price and no more issues.
The [joint header envelope](ZstdHeaderEnvelope.md) bounds
the escaped byte cost. If the representative is replaced
by the plain block, its issue count can only decrease by
[the direct simulation](WavePlainIssues.md). [IssueRegret](../RCompress/Formats/Zstd/Joint/IssueRegret.lean) proves
that every target is covered within the additive allowance
without charging an extra issue, and that every resulting
price is physically attainable.

## What survives repricing?

[ZLossStudy](../ZLossStudy.lean) measures 72 settings across six inputs, four issue
widths and three history budgets. Of 83 efficient block pairs,
75 have exact covers from the older witnesses. Eight lose
one byte after repricing. Those cases all use the 39-byte
threshold fixture with enough history to admit distance
three. The 38-byte prefix has no loss. Reproduce [ZLoss](Data/ZLoss.csv)
with `lake exe ZLossStudy | cmp - Research/Data/ZLoss.csv`. The allowance is an upper bound for a fixed
issue budget and a fixed legal menu. It is not a bound
on CPU time or general compression ratio.
