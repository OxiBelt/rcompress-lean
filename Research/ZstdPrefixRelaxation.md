# A common order for four comparison algorithms

## Check the decision inside the solver

[PrefixRelaxation](../RCompress/Formats/Zstd/Joint/PrefixRelaxation.lean) requires every supplied method to implement exactly
the [feasible-price order](ZstdFeasiblePrices.md). Four
choices are available. They use exhaustive masked checking,
a [reduced product](ZstdFeasibleBasis.md), independent
[inner maxima](ZstdFeasibleMaximum.md) or the [ordered
merge](ZstdOrderedContext.md). The decision starts with
the direct decoder continuation and requires a shared
position before comparing fees.

An arbitrary equal-state pair has the same position.
For valid successor rows the position is the actual
remaining length. The predecessor proof applies there,
and the [auxiliary finish](ZstdPrepaidMachine.md) gives
the required closing inequality. These properties supply
the generic relaxed parser's obligations.

## Local checks

[ZAdaptStudy](../ZAdaptStudy.lean) takes complete equality-pruned rows from six
reference searches. After the new comparison the 809
labels reduce to 140 with strict savings in fifty rows.
All four methods keep the same witnesses. The ordered
implementation's pruning trace contains 1,498 tests.
Reproduce [ZAdapt](Data/ZAdapt.csv) with `lake exe ZAdaptStudy | cmp - Research/Data/ZAdapt.csv`.

This experiment uses postprocessing. It does not include
how earlier rows change when their incoming labels are
already pruned.
