# Optimize peak and aggregate probe regret together

Score a tree on the workload by the largest and the sum of its
per-input regrets. A duplicate occurrence contributes to the sum
again. A zero-length workload scores every valid tree at zero.
Validity still ranges over the entire Boolean domain, including
assignments the workload never exercises.

[ProbeTrade](../RCompress/Algorithms/Waves/ProbeTrade.lean) lifts [pointwise savings](LZProbeSavings.md) through both
aggregates and prunes by the componentwise order. Every feasible
score is covered. The chosen witnesses need not have identical
paths at equal scores.

[JTradeStudy](../JTradeStudy.lean) varies uniform, live-weighted, all-dead and repeated
singleton workloads. At three edges with H = 4 and A = 1, the
uniform cube gives (3,11) and (4,5). Adding fifty blank inputs
leaves (3,11) alone. Reproduce [JTrade](Data/JTrade.csv) with `lake exe JTradeStudy | cmp - Research/Data/JTrade.csv`. The chosen
multiplicities are synthetic. Preserve the individual workload
when comparing policies in a future port.
