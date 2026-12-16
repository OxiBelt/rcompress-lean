# One reverse step for repeat-aware pricing

## Product state and additive price

[ChoiceMachine](../RCompress/Formats/Zstd/Reverse/ChoiceMachine.lean) combines the [compact physical machine](ZstdResidualSolver.md)
with the [reverse demand](ZstdOffsetPreimage.md) for the
remaining tags. Given the actual token and proposed offset,
compute the delayed transition and both header increments.
In parallel calculate the incoming requirement for the
chosen tag. The physical state excluding that requirement
is exactly the explicit-token update.

The committed charge is the sum of variable sequence bits
already known, any raw payload cost and current header
fees. The initial two header bytes can be paid once at
close. The still-pending literal fee then gives the [full
price](ZstdChoiceLedger.md). No concrete entering triple
is needed until a suffix is actually selected or rejected.

## Controls

[YLedgerStudy](../YLedgerStudy.lean) simulates 742 assignments across five inputs and
recomputes every intermediate position, boundary and charge
from its underlying suffix. All 5,103 transitions agree.
Reproduce [YLedger](Data/YLedger.csv) with `lake exe YLedgerStudy | cmp - Research/Data/YLedger.csv`. The actual search still needs
a proof that every tag not offered is unnecessary and
that the final requirement matches the starting history.
