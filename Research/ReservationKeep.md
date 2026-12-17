# A one-bit membership test

[PivotChanges](../RCompress/Algorithms/Reservation/PivotChanges.lean) first proves the general criterion. The [canonical rule](ReservationCanonical.md) keeps k at the end of an equal-parent plateau, which is equivalent to retaining the final index or testing that the next parent increases. The [binary transition](ReservationBitStep.md) therefore reduces selection to k+1 = L(v) or bit k+1 of v+1 clear.

[NVChangeStudy](../Experiments/NVChangeStudy.lean) compares membership with the original price-jump computation in [NVChange](Data/NVChange.csv). Every control retains the last valid position. The explicit end condition matters since the highest set bit does not indicate a further capacity. Reproduce with `lake exe GrowthShiftStudy NVChange | cmp - Research/Data/NVChange.csv`.
