# A sharp five-stage reduction for dictionary words

[ReductionBounds](../RCompress/Formats/Brotli/Scalars/ReductionBounds.lean) bounds the number of leaves by the larger of the two group counts, including a possible rejection leaf for unequal counts. Both byte lengths must be at most 31. For an affixed transform, check this condition on the correctly isolated core.

The comparison measures different operations. Serial visits include testing paired groups and can terminate early. The tree counts only joins after all leaf constraints have been computed. Neither count suffices for a native speed prediction.

[LTCostStudy](../LTCostStudy.lean) records the checks in [LTCost](Data/LTCost.csv). Reproduce with `lake exe LTCostStudy | cmp - Research/Data/LTCost.csv`.
