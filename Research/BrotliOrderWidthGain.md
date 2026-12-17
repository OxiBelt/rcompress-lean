# Exact width savings as covered prefixes

[OrdinalSavings](../RCompress/Formats/Brotli/Snapshots/Order/OrdinalSavings.lean) sums the isolated threshold prices. At rank width B there are B such indicators. A local width of w succeeds exactly at thresholds w through B−1. The saving is B−w. Because powers of two are distinct, at most one of the indicators can contribute for a given subset.

Compute the active-size test once per subset. If it fails, the cell still needs its predecessor optimum but requires no page membership checks. With sixteen labels the only nonzero possibilities occur at cardinalities 1, 2, 4 and 8. The reduction applies to width units. Partial-page sizes and byte rounding are accounted for later.

[MNUtilityStudy](../Experiments/MNUtilityStudy.lean) varies both permutations and required subsets, and compares summed rewards with the direct bit width and the active-size shortcut in [MNUtility](Data/MNUtility.csv). Reproduce with `lake exe OrderPagesStudy MNUtility | cmp - Research/Data/MNUtility.csv`.
