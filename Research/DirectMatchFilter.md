# Filter matches before suffix lookup

## A selector contract

Given a [coding simulation](DirectMatchOrder.md) test,
compare positive copies of equal length using the two
occupancy probes. Other tokens remain comparable to
themselves. Keeping this extension reflexive makes it a
preorder over the entire token type. Only legal admitted
graph edges enter the pool. [MatchFilter](../RCompress/Algorithms/Waves/MatchFilter.lean) prunes that pool before
reading successor rows. The `Selector` record requires
sound membership and coverage at every coordinate.

Equal token values and schedule-equivalent physical choices
can collapse to one occurrence. The retained identity may
differ on a tie. The contract preserves the availability of
a dominating edge for each transition. Exact preservation of
the global price set also needs a parser recurrence that uses
this contract.

## Costs

A pool of E edges may require E(E−1) directional tests with
the simple [insertion filter](WavePreorderPruning.md). Each
test can reject unequal lengths cheaply, but generating all
lengths and visiting all pairs can be expensive. Wins in
successor proposals must pay for these comparisons. A
finite-state coding test can itself be substantially dearer
than a scalar comparison.

[PFilterStudy](../PFilterStudy.lean) uses five inputs, four widths and five allowances.
The aggregate admitted count is 77,968, with 43,488 retained
under a synthetic additive logarithmic price and 23,739 under
the earlier synthetic two-state coding model. The workloads
have different objectives and do not rank the models.
Reproduce [PFilter](Data/PFilter.csv) with `lake exe PFilterStudy | cmp - Research/Data/PFilter.csv`.
