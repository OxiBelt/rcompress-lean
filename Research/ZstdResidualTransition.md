# Replace the count after every advance

## Settle each rise online

Start with the current header payment and its [exact
index](ZstdExactClasses.md). For an advance d, read the
increment from the index's curve. Add d to its representative,
then classify this new count at the new horizon r. Discard
the representative. This uses constant arithmetic per update.
It carries only a distance or an exceptional tag for each fee.

[ResidualTransition](../RCompress/Formats/Zstd/Joint/ResidualTransition.lean) proves that d+r ≤ h makes this reset exact. From the
old horizon equality follows equality over every shifted
continuation through r. The computed incremental payment
also agrees with the original count. `telescope` proves the
result after any number of advances, including zero advances
that reduce the available horizon.

## Check transitions with different shrink rates

[ZAdvanceStudy](../ZAdvanceStudy.lean) runs 1,099,089 scenarios over nine horizons and three
meters. In 272,032 initial count and horizon pairs the starting
representative differs from the actual count. Both the new
index and the cumulative payment match the direct count for
all three test plans. Reproduce [ZAdvance](Data/ZAdvance.csv) with `lake exe ZAdvanceStudy | cmp - Research/Data/ZAdvance.csv`.

An encoder must prove the horizon precondition. In the
block-local model, a match consumes at least three source
bytes so floor(i/3) is sufficient for the remaining match
count. A future reference taking fewer source bytes would
require a new bound.
