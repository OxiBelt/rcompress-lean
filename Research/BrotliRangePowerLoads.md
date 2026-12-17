# Discounts for exact power-of-two units

[PowerDiscounts](../RCompress/Formats/Brotli/Snapshots/Order/PowerDiscounts.lean) begins by charging every query two logical slot requests. If the interval width is already exactly the active dyadic width, one of these requests can be removed. The set of useful periods contains each power through M exactly once. A pair of isolated-sum arguments and finite sum exchange establish the reindexing.

The discount applies per page at that period. A discount counted only once per period would be insufficient. A scale already equal to the unit can have many pages. For example, unit one contributes M+1 discounts whenever M is positive.

[MSOneStudy](../Experiments/MSOneStudy.lean) enumerates useful periods while advancing a scale and compares the single-read count with the compact exponent sum in [MSOne](Data/MSOne.csv). Reproduce with `lake exe RangeCountsStudy MSOne | cmp - Research/Data/MSOne.csv`.
