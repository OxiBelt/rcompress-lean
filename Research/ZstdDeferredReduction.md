# Recover every normal-parse byte price

## Two projections

For a [fine winner](ZstdDeferredPrices.md), take the
token witness and its exact task list. Its computed
price projects to the anchor quote and its tokens are
normal. Conversely any direct price in the normal
domain has a fine-price witness under the machine.
The answer covers that witness, and monotone division
preserves the inequalities.

[DeferredReduction](../RCompress/Formats/Zstd/Reverse/DeferredReduction.lean) reapplies Pareto selection after rounding.
The number of rows stays at most source length plus
one. In this theorem the normal-domain price still
uses an arithmetic quote. Equivalence with actual
repeat assignments follows under the separate initial
state condition.

[UReductionStudy](../UReductionStudy.lean) compares the executable projection with
direct enumeration of all normal paths for six sources,
two widths and two depths. All 34 prices agree. There
are 1,150 normal paths and 3,238 possible assignments
across them. Reproduce [UReduction](Data/UReduction.csv) with `lake exe UReductionStudy | cmp - Research/Data/UReduction.csv`. No row
disappeared on final projection in this sample. The
general proof does not require that coincidence.
