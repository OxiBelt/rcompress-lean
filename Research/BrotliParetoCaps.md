# Recover the best assignment under any per-bank cap

[StorageSelection](../RCompress/Formats/Shared/Search/Trade/StorageSelection.lean) scans the retained witnesses, keeping only those within the integer bit limit. If any legal assignment meets that limit, a covering survivor also meets it and cannot score worse. This proves the minimum on the smaller set is a global minimum.

The cap applies to a dictionary and one base length. It excludes working storage of the optimization procedure and cannot be used as a bound on a complete resident library. The test grid in [MABudget](Data/MABudget.csv) from [MABudgetStudy](../Experiments/MABudgetStudy.lean) includes exact boundaries and one-bit changes. Reproduce with `lake exe BrotliLimitsStudy MABudget | cmp - Research/Data/MABudget.csv`.
