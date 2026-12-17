# Predict a full packed request before walking the path

[MarkLimits](../RCompress/Algorithms/Reservation/MarkLimits.lean) takes a pair of independent caps on live UInt64 payload words and the cumulative number of scalar bit probes. A full success needs the installed words, the forward meter and the [exact reverse bill](ReservationPackedReplay.md). An obstruction needs no reverse pass. This permits the last check to use the terminal price without first reconstructing the solution.

[NQBudgetStudy](../Experiments/NQBudgetStudy.lean) compares the prediction with direct traversal in [NQBudget](Data/NQBudget.csv). The zero marker costs one word even when the solution is empty. Word writes, arithmetic, the returned plan and general memory overhead are outside these two resources. Reproduce with `lake exe GrowthAdmissionStudy NQBudget | cmp - Research/Data/NQBudget.csv`.
