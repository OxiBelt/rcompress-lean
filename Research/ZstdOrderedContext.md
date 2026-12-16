# Price a sorted sweep and retain the crossover

## From the table to the decision

[OrderedContext](../RCompress/Formats/Zstd/Joint/OrderedContext.lean) sorts the charged limits and reuses the strict order
of delayed-length events. Permutation preserves the exact
universal condition. The [linear merge](ZstdTrailingSweep.md)
then suffices. For an active comparison there are at most
15 copy eligibility tests, ten insertion comparisons and
78 scan iterations after price generation. All three
bounds are proved separately. The short-horizon terminal
test skips this stage entirely below four.

## Counterexample to always sorting

[ZSortedStudy](../ZSortedStudy.lean) exposes the internal costs even at masked horizons.
For each of ten horizon settings, 64 ordered pairs and four
signed credits give 256 controls. It checks all decisions
against both the projected and direct constrained product.
The direct work proxy counts eligibility tests only through
the first failing literal. The ordered proxy adds insertion
comparisons, copy tests and merge iterations. It omits
maximum-selection internals, allocations and preprocessing.

At horizon four the ordered count is 2,560 versus 1,172.
At 131,072 it is 12,303 versus 21,559. Even there, only
150 of 256 trials favor this unit-weight proxy. The latter
is sensitive to the cost of a scan iteration relative to a
single filter test. Keep the unsorted alternative in any
future calibration. Reproduce [ZSorted](Data/ZSorted.csv) with `lake exe ZSortedStudy | cmp - Research/Data/ZSorted.csv`.
