# Make room at the cheapest offered slot

[DisplacedSlot](../RCompress/Formats/Zstd/Catalogue/Allocation/DisplacedSlot.lean) starts with any competitor assigning b to the first source. To move the head to offered slot a, replace a by b in the remaining assignment list. Since b previously belonged to the head, this substitution cannot collide. No assumption that the whole pool is used is necessary.

[NJMoveStudy](../Experiments/NJMoveStudy.lean) counts assignments where a is free, already selected for the head, or held by another source. [NJMove](Data/NJMove.csv) records how many actual assignments change. Identifiers are abstract in this first step. Later studies constrain them to representable fields and checked private installations. Reproduce with `lake exe AllocationCostStudy NJMove | cmp - Research/Data/NJMove.csv`.
