# Exact Pareto recurrence for issue menus

## The recurrence

For each endpoint e and mode m, read the complete antichain of
prefix prices at L(m,e), the [earliest valid start](WaveLimits.md).
If the predecessor is strictly earlier, append one m issue to
every retained schedule there. Merge all proposed labels and
remove dominated prices using the [ordered extension](WaveOrder.md)
contract. Empty input has one empty plan. Empty plateaus and
unreachable prefixes need no fabricated price.

[WaveFrontier](../RCompress/Algorithms/Waves/WaveFrontier.lean) proves two properties independently at every endpoint.
All retained labels have a schedule and the reported price.
Every legal schedule has a retained label no worse on every
coordinate. Given any competitor, use the mode-prefix lemma
on its last issue and apply monotonicity to the stored price
covering the shortened prefix. Incomparability then gives
`Metric.optimal`, an equivalence between returned prices and
attainable nondominated prices. Tied traces are represented once.

## Costs and evidence

For M modes and at most F survivors in a prefix, a row tries
at most MF extensions. The generic filter compares labels to
its current antichain. Its transient width can exceed the final
number of survivors. A conservative comparison bound per row
is quadratic in the proposal count. There is no general theorem
that F is small. Separate the costs of computing L, storing
rows, keeping traceback information and materializing bytes.

[WFrontStudy](../WFrontStudy.lean) compares the dynamic result with all-pairs checks of
exhaustively enumerated prices. For each trace it minimizes
issue count alongside either cumulative or maximum stage count.
It also executes every stored witness. On the 243 five-byte
traces, both studies have 123 inputs with more than one
nondominated price. The cumulative version returns 381 prices
and the peak version 369. These are sums of separate frontiers
and do not identify a universal mode. Reproduce [WFront](Data/WFront.csv) with `lake exe WFrontStudy | cmp - Research/Data/WFront.csv`.
