# A closed expression for the number of choices

[ClosedCount](../RCompress/Algorithms/Reservation/ClosedCount.lean) splits the [population count](ReservationPrice.md) into bit zero, the leading one, and the [interior bits](ReservationInteriorBits.md). The leading bit is always set for n > 0. For v > 0 the leading and lowest positions are different, so removing those two contributions gives the exact interior correction. At v = 0 the positive-case argument would count the same bit twice.

[NVFormulaStudy](../Experiments/NVFormulaStudy.lean) compares the closed formula with the list of optimal histories in [NVFormula](Data/NVFormula.csv). The closed form requires popcount and integer logarithm of n in the abstract model. The Lean population reference explicitly traverses the bit positions. Reproduce with `lake exe GrowthShiftStudy NVFormula | cmp - Research/Data/NVFormula.csv`.
