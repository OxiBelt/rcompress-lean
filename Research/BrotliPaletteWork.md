# What the second search pass would cost

[LookupBudget](../RCompress/Formats/Brotli/Snapshots/LookupBudget.lean) identifies a one-unit discount at the first occurrence of each distinct stamp. A miss followed by insertion at ordinal j examines j old entries. Every later hit at j examines j+1. Stable ordinals preserve this equality across all future insertions. A new search pass against the completed table would lose the first-occurrence discount as well as duplicating comparisons.

The model is linear equality search. At cap K on a row of N stamps the worst-case bound is NK. The proof counts neither stamp computation nor writes, allocation or packing. On failure it bounds the cost through the blocked value. The fallback's own work must be charged separately.

[MKCostStudy](../Experiments/MKCostStudy.lean) counts individual comparisons with an independent loop at six capacities per row in [MKCost](Data/MKCost.csv). The relabel column is the hypothetical second pass for successful cases. It is zero on failure. Reproduce with `lake exe PaletteDiscoveryStudy MKCost | cmp - Research/Data/MKCost.csv`.
