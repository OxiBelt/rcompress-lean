# Pareto mixtures of address generators

## Dynamic program

For a fixed uncertainty interval [L,H], charge a decision its
extra cost relative to the better choice at each endpoint.
These per-copy penalties add. Process the input from the tail.
For each surviving suffix, prepend each of the two decisions and
add the two penalties, preserving the flag list. The empty suffix
has one zero row. Use [preorder pruning](WavePreorderPruning.md)
on each resulting pool of at most twice the previous width.

[SetupPareto](../RCompress/Algorithms/Waves/SetupPareto.lean) proves that any full assignment factors as a choice and a
suffix, extension preserves domination, and every surviving
witness realizes both costs. `optimal_points` identifies the
projection with exact Pareto efficiency. A comparison at a
particular endpoint is insufficient. Retain both coordinates
until selecting an objective.

## Bound and limitations

The policy calibrated to H has zero loss at H. Its loss at L
bounds the first coordinate of every survivor, since a larger
value would be dominated. The reversed argument bounds the
second. Both coordinates are individually unique on an antichain.
This gives the smaller of the two cross-losses plus one as an
integer cardinality bound. At width K on the preceding suffix
the simple insertion implementation can use as many as
2K(2K−1) comparisons. The numerical bound gives no polynomial
guarantee in the bit length of the costs. The flags in this
prototype permit execution via [binding](WaveSetupEnvelope.md).

## Checks

[WPairStudy](../WPairStudy.lean) compares the solver with an exhaustive product and
all-pairs dominance on four families through eight jobs.
Among 2,044 mask instances there are 640 surviving pairs.
On the largest equal-job case 256 masks collapse to nine.
On weights 1,2,4,…,128 all 256 remain, and the last insertion
pass uses 65,280 comparisons. The cost field records just this
last pruning call, excluding earlier suffixes and the separate
evaluation of the counter. Reproduce [WPair](Data/WPair.csv) with `lake exe WPairStudy | cmp - Research/Data/WPair.csv`.
