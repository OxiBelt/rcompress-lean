# Separate fixed and movable contributions

[FieldAccounting](../RCompress/Formats/Zstd/Catalogue/Allocation/FieldAccounting.lean) proves a partition identity without requiring a complete manifest for every frame. This is important for implicit zero requests. The price of every nonmovable request stays in the total, so paired comparisons can cancel it without understating absolute output sizes.

[NJCostStudy](../Experiments/NJCostStudy.lean) rotates a variable number of movable labels and directly compares the two summands against frame-by-frame cost in [NJCost](Data/NJCost.csv). The synthetic records are for charge accounting. They do not assert that every generated semantic header and empty body would be a legal stream. Reproduce with `lake exe AllocationCostStudy NJCost | cmp - Research/Data/NJCost.csv`.
