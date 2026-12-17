# Evaluate alternative policies from one packet log

[RepriceTrace](../RCompress/Algorithms/Reservation/RepriceTrace.lean) projects each observation onto another policy, ignoring the old charge. Because the reference event sequence depends on the input, packetization and credit alone, the result equals a fresh execution with that policy. The theorem applies to every list of candidate policies, including repeats.

This replaces repeated parsing by arithmetic over event lengths. The direct predictor may reconstruct a schedule for each event. Its work is outside the forecast and should be counted if integrated in an online selector. A recorded profile also does not predict future unrelated wire inputs.

[OBSameStudy](../Experiments/OBSameStudy.lean) spans echo sizes, complete and short budgets, joined and split inputs and late extra bytes in [OBSame](Data/OBSame.csv). Reproduce with `lake exe GrowthQuoteStudy OBSame | cmp - Research/Data/OBSame.csv`.
