# Three maxima in at most 81 samples

## Normalize the individual maxima

For either counter, use its [representative](ZstdExactClasses.md)
and compute the [signed margin](ZstdHeaderMargins.md).
Subtract the initial difference because both initial payments
are already in the ledger. For the unfinished literal run,
use the maximum resolved cost difference including the
class penalty. This quantity is constant between the
[merged boundaries](ZstdPendingMerge.md).

[PriceFactors](../RCompress/Formats/Zstd/Joint/PriceFactors.lean) proves attainment and the separate upper bounds for
each operand pair, including artificial indices. Each header
needs at most four trials and the delayed field at most
73. Thus at most 81 sampled positions suffice, plus fixed
initial fee evaluation, boundary generation and arithmetic.
This is a bound on factor evaluations. Resolving a delayed
position itself involves table work on both sides.

## Scalar controls

[ZFactorsStudy](../ZFactorsStudy.lean) scans each factor and its returned witness for every
pair in a six-state fixture across eight horizons. At 4,096,
36 pairs would contain 825,439,272,984 triple slots before
any shortcut. The independent reference checks 344,160
one-dimensional positions. The reduced lists take 1,044
slots with a maximum of 47 per pair. No exhaustive traversal
of the large product was executed. At zero even a single
direct comparison can beat three separate samples.
Reproduce [ZFactors](Data/ZFactors.csv) with `lake exe ZFactorsStudy | cmp - Research/Data/ZFactors.csv`.
