# A uniform saving of at least one byte per page

[UnitsCost](../RCompress/Formats/Brotli/Snapshots/Pages/UnitsCost.lean) uses page sizes of at least eight. There can be at most 4,096 pages in the stated domain. Each contributes at most four to the total width. Hence endpoint fields require no more than fifteen bits each, and their array occupies at most two bytes per page. The original explicit directory used three bytes per page with the same data.

This is a retained-space guarantee. The query now needs two endpoint values in the general case, one when reading the first page. Byte traffic and the number of dependent accesses require additional analysis. The exact comparison with an unpaged row also accounts for all per-page padding.

[MLTotalCostStudy](../Experiments/MLTotalCostStudy.lean) checks global, constant and grouped widths over ten lengths and seven units in [MLTotalCost](Data/MLTotalCost.csv). It compares the formula to actual packed arrays through the maximum population. Reproduce with `lake exe LabelEndpointsStudy MLTotalCost | cmp - Research/Data/MLTotalCost.csv`.
