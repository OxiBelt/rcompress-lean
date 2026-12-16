# A zero-saving common witness leaves the table alone

[ZeroSaving](../RCompress/Formats/Zstd/Templates/Schedule/Robust/ZeroSaving.lean) traces the exact comparison rule. A strictly preferred proposal must save more than a nonnegative incumbent. If the final common saving is zero, no proposal could have replaced it. Induction recovers an empty mark list and the reflected witness is empty as well.

This property concerns the common fallback. The robust decision may still use a positive-benefit exit that costs the same immediately. Changing the common tie break could invalidate the amortized proof even if minimum-byte correctness survived.

[KRNeutralStudy](../KRNeutralStudy.lean) separates common and policy decisions on repeated tie chunks and empty input in [KRNeutral](Data/KRNeutral.csv). Reproduce with `lake exe KRNeutralStudy | cmp - Research/Data/KRNeutral.csv`.
