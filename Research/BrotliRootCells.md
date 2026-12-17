# Exposing the score along with its order

[OptimumCell](../RCompress/Formats/Brotli/Snapshots/Order/OptimumCell.lean) keeps the total already present in the optimizer result. Equality of rewards on all reachable masks preserves the packed calculation. Equality with the unbounded solver then identifies the score as the prefix objective of the recovered permutation. This step rules out using a saturated, approximate or normalized surrogate in the inverse.

The predecessor table still reconstructs an order. The saving concerns additional evaluation of that order across the original labels. An implementation using rolling scores without predecessor information would need another reconstruction argument.

[MTCellsStudy](../Experiments/MTCellsStudy.lean) checks the independent objective, reversed predecessor witness and the recovered points for both scan and table policies. See [MTCells](Data/MTCells.csv). Reproduce with `lake exe RootChoiceStudy MTCells | cmp - Research/Data/MTCells.csv`.
