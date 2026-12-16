# Minimum charges of full custom tables

[ComponentPrice](../RCompress/Formats/Brotli/Reference/ComponentPrice.lean) uses the last valid word index to bound the extent of the actual data array, then includes 28 width bytes. It bounds recipe cost using the count of operations even when every affix is empty. List membership suffices to charge an item. Distinct elements can be charged additively.

These are component charges. Several bindings may point to the same table. Multiplying the word cost by the number of bindings would overestimate the space necessary for a large address.

[LVCostStudy](../LVCostStudy.lean) records the checks in [LVCost](Data/LVCost.csv). Reproduce with `lake exe LVCostStudy | cmp - Research/Data/LVCost.csv`.
