# Transport the selector and complete answer

## The solver can still consume the same graph

The [offset simulation](ZstdResidualFilter.md) concerns
token offers, not the closing charge. Those offers are
definitionally unchanged. Reuse their edge lists and
all the old schedule comparisons. At the end of a
complete source parse [price equality](ZstdPrepaidMachine.md)
transports the witness and every attainable price.
[PrefixSelector](../RCompress/Formats/Zstd/Joint/PrefixSelector.lean) proves the full result, including arbitrary
earlier history allowances on the closed parse graph.

The transferred answer is for the original stored-price
machine. This distinction is important because a partial
candidate includes a provisional literal completion,
while a complete candidate has that completion only if
the path actually selected the corresponding literals.

## Controls

[ZBridgesStudy](../ZBridgesStudy.lean) compares four sources with history budgets zero,
three and seventeen at three widths. The 36 runs match
on all 1,373 edges and 41 fine prices. The sampled
witnesses happen to agree and all decode correctly.
Reproduce [ZBridges](Data/ZBridges.csv) with `lake exe ZBridgesStudy | cmp - Research/Data/ZBridges.csv`. The current controls retain
the ordinary equality-based row order to isolate the
effect of the new closing charge.
