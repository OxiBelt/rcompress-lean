# The exact unit-chain Pareto set without a DP table

## Exact result

For n unit-distance operations and dyadic menu width W = 2^R,
put S = floor(n/W)R + l(n mod W), using the tail depth from
[WaveCapacity](WaveCapacity.md). At each s from zero through S
there is exactly one nondominated price

    (max(ceil(n/W), n−B(R,s)), s).

[StageSpectrum](../RCompress/Algorithms/Waves/StageSpectrum.lean) calls the enumerated set `spectrum`. Its equality to the
independent attainable frontier follows from the
[capacity lower bound](WaveStageEnvelope.md), the
[constructive schedule](WaveStageWitness.md) and strict decrease
of the issue bound before S. `sharp` proves that S+1 is the
actual number of distinct prices. Combined with the general
upper bound this certifies the worst case for every length, not
only for complete groups of W.

## A direct query

Given a hard total stage limit, take s equal to the lesser of that
limit and S. `constrained` proves that the
[three-descriptor answer](WaveStageGroups.md) is admissible and
minimizes issue count against every feasible schedule within the
budget. A price can be evaluated without enumerating the other
points. Reporting all S+1 points requires at least as many output
items. Empty inputs and a depth-zero menu need no division.

[WSpectrumStudy](../WSpectrumStudy.lean) checks all budgets through three beyond saturation on
119 small frontiers. The larger cases evaluate counts and direct
queries only. At length 1,048,576 and width 64 the exact price set
has 98,305 elements. The minimum count is 16,384 issues. Half the
saturating stage budget permits 532,480 issues at best under this
model. Reproduce [WSpectrum](Data/WSpectrum.csv) with `lake exe WSpectrumStudy | cmp - Research/Data/WSpectrum.csv`.

This is an adversarial family for the cross-token substitution
model. A real implementation should compare the earlier periodic
broadcast path, which can avoid these chains. The bound need
not hold when that path is added to the action menu.
