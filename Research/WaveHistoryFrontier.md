# Only adjacent frontier equality matters

## Why local equality can replace global dominance

Fix a parse and a monotone scheduler metric with a partial order.
Increasing the permitted history can only add schedules to the
independent family. A price x efficient at the current bound
cannot have been strictly dominated at any smaller bound. If x
was attained before, it must therefore be efficient at the
immediately preceding bound. Conversely a repeat is already
available at a smaller history and cannot be globally efficient.

The [interval walk](WaveHistoryEvents.md) skips many numerical
limits. All of the skipped limits have the same legal schedules
as the previous representative. The previous frontier therefore
suffices even if the representatives are far apart. In [HistoryFrontier](../RCompress/Algorithms/Waves/HistoryFrontier.lean),
`Prior` only makes an assertion about prices still efficient
at the **new** cap. Applying equality to every attainable price
would be unsound after an old dominated price leaves the frontier.
`prior` and `skipped` justify exactly this restricted contract.

## From budgets to real storage

`At` demands the actual largest backreference and an executed
schedule price. `equivalent` characterizes the joint antichain
by local efficiency and first attainment. A strict excess of
authorized over actual history would imply an earlier witness.
`filter` then certifies that the simple equality filter has this
meaning. It needs decidable equality on the price type in addition
to the order used by the ordinary solver.

## Evidence and transfer

[WNewStudy](../WNewStudy.lean) tests total stages and peak stages separately across six
token families and five widths. All 380 class frontiers agree with
an archive of earlier prices. The grid gives 893 new prices,
467 duplicates and 818 dropped labels. The previous by current
frontier sizes sum to 6,267 comparison pairs, against 29,747 for
the historical price sets. These are full Cartesian product sizes.
Early-exit tests may make fewer comparisons. Reproduce [WNew](Data/WNew.csv)
with `lake exe WNewStudy | cmp - Research/Data/WNew.csv`. Keep two adjacent price collections while streaming
the result. Never discard a globally efficient earlier pair
just because its price left the latest frontier.
