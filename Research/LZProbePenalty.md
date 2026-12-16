# Identify which inputs influence edge order

Subtract the [certificate optimum](LZProbeMinimum.md) from the
[scan charge](LZProbePrefixCost.md). The shared test is essential
whenever some fee succeeds. For a live suffix all observed keys
are then necessary. For an empty suffix only the shared test
would have sufficed in hindsight.

[ProbePenalty](../RCompress/Algorithms/Waves/ProbePenalty.lean) assigns rA to this last class. Among the other inputs only
the one where every bit is false can contribute a positive residual.
Its fixed premium is max(0,nA−H). The two terms never overlap on
one input. The greater general upper bound nA follows from the
prefix length bound.

[JPenaltyStudy](../JPenaltyStudy.lean) tests reverse order on all assignments through nine
edges, checking direct regret and the separate contributions at
five weights. Reproduce [JPenalty](Data/JPenalty.csv) with `lake exe JPenaltyStudy | cmp - Research/Data/JPenalty.csv`. Removing inputs from
order optimization requires restoring their fixed contribution
before comparing with the header-first strategy.
