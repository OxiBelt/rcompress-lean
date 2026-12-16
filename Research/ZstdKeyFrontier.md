# Workload-specific plane frontiers

## The feasible domain includes repeats

A job gives a column store, a query and an ordered list of
indices. Charge two natural-valued functions of the active
length at every stage, summing across the jobs on a common
order. [KeyFrontier](../RCompress/Formats/Zstd/Joint/KeyFrontier.lean) proves a complete frontier for this domain.
The [duplicate elimination theorem](ZstdKeyNormalize.md)
works simultaneously for every query and both tariffs.
At most 120 representatives are needed before pruning.

The example tariffs are one read per active lane and one
batch per w compacted lanes, rounding up each stage. The
score excludes both gathering survivors and the search
for the best order. For a regularized choice add a fixed
startup tariff per nonempty stage to the desired total.

## Counterexample-guided grid

[ZOrderCostsStudy](../ZOrderCostsStudy.lean) computes all order prices and compares the solver
with independent pairwise elimination. The first 36 synthetic
inputs at three widths all have a single efficient pair.
This negative result motivated a fixture with two competing
partitions of eight candidates. At width four the fixture
has 11 reads in four batches or 12 reads in three. At width
eight it has 11 in three or 12 in two. Combining it with
two other queries restores a single efficient point.

Reproduce [ZOrderCosts](Data/ZOrderCosts.csv) with `lake exe ZOrderCostsStudy | cmp - Research/Data/ZOrderCosts.csv`. The 114 workloads retain 116
price pairs. No comparison between different workloads
determines the winner for any one of them.
