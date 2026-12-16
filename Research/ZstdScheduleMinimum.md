# From maximum savings to a minimum byte count

[FixedMinimum](../RCompress/Formats/Zstd/Templates/Schedule/FixedMinimum.lean) combines a real path achieving at least the reported saving with the comparison against all paths. Applying the comparison to that same witness forces equality. This prevents saturated subtraction from hiding an invalid claim above the baseline.

On k identical one-origin jobs with P = 41 and R = 27, starting warm costs 27k. Starting empty costs min(41k,27k+H). The empty case includes k = 0. Choosing a table in advance is never worth more than its fee.

[KQOptStudy](../KQOptStudy.lean) records these 1,446 comparisons in [KQOpt](Data/KQOpt.csv). Reproduce with `lake exe KQOptStudy | cmp - Research/Data/KQOpt.csv`.
