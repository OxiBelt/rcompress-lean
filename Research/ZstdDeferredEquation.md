# Exchange the explicit and predicted charges

## Account before dividing

The forward definition sums length and offset entropy
bits, eight times the literal storage size and the
scaled overhead for the command count. Retagging
preserves every non-offset field. The [reverse scan](ZstdDeferredAccount.md)
accounts for its predicted values without materializing
their full list.

[DeferredEquation](../RCompress/Formats/Zstd/Reverse/DeferredEquation.lean) proves a cross-sum equality on arbitrary token
lists and literal modes. To recover the actual quote
for a legal parse, choose the literal mode from the
source and divide once after closing all terms.
This allows algebraic comparison even when hypothetical
tags cannot execute. Summing individually rounded
offset changes would lose fractional bytes.

## Boundary probes

[UBalanceStudy](../UBalanceStudy.lean) covers six literal counts including 31, 32,
4,095 and 4,096 and nine sequence counts including
127 and 128. Its two synthetic literal modes exercise
the arithmetic independently of whether the supplied
zeroes require that mode. Of 108 combinations, 96
reduce the scaled price and 42 reduce the projected
byte count. Reproduce [UBalance](Data/UBalance.csv) with `lake exe UBalanceStudy | cmp - Research/Data/UBalance.csv`. A later
search still has to eliminate or normalize any path
with an unrealizable prediction.
