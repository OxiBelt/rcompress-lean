# Search parses and repeat values together

## Joint search without an arbitrary representative

The [nondeterministic tariff](ZstdChoiceOffers.md) supplies
the history-constrained transitions. Insert it into the
shared circular search, preserving earlier issue and room
comparisons. Reapply Pareto selection after flooring
scaled costs. [ChoiceSearch](../RCompress/Formats/Zstd/Reverse/ChoiceSearch.lean) proves the result for the bounded
route domain and gives exact [product oracle](ZstdChoiceOracle.md)
equality for full depth. Every chosen witness also has a
valid offered interpretation with its actual terminal
repeats and corresponding direct replay.

## Dominant storage risk

[YSearchStudy](../YSearchStudy.lean) logs all rows, including the boundary, for five
sources at widths four and eight and history allowances
zero, three and nine. Of 3,997 retained root candidates,
712 close on the initial history. Across all rows 20,887
labels are retained over the 30 requests. Only 39 final
prices remain.

The 15-byte period-four case at width eight and allowance
nine retains 5,094 labels across rows. At the root, 178
of 679 labels satisfy the initial requirement. Two
efficient prices survive. Reproduce [YSearch](Data/YSearch.csv) with `lake exe YSearchStudy | cmp - Research/Data/YSearch.csv`.
The count of all rows is diagnostic. The production
hypothesis would use a circular set of live rows.

Late initial-history rejection and equality-only pruning
are costly even before real entropy coding. This solver
is an exact reference, not an argument for materializing
all those states in a native implementation.
