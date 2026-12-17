# Identify exactly what changes when the schedule changes

[InvariantEvents](../RCompress/Algorithms/Reservation/InvariantEvents.lean) extracts the full reference history and cancels the common delivered prefix. The remaining output arrays must agree. The equality includes pauses and unsuccessful completion. A match of total file length alone would have been insufficient for comparing streaming behavior.

[OBUniformStudy](../Experiments/OBUniformStudy.lean) pairs policies at packet boundaries around an echo, including under-credit and trailing-byte cases in [OBUniform](Data/OBUniform.csv). The number of pending controller entries is intentionally absent from the shared event. The policies can change that quantity even when delivered data and future parsing are identical. Reproduce with `lake exe GrowthQuoteStudy OBUniform | cmp - Research/Data/OBUniform.csv`.
