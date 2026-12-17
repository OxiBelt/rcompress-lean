# Sum the benefits of a common projection

[ActivationCredit](../RCompress/Formats/Shared/Search/Share/ActivationCredit.lean) computes max(0, min(scan, post) − project) for each class. This is the amount it could save if the projection were available for free. Summing over classes preserves the closed and enabled totals and avoids charging a shared table separately to each user.

This method also handles a family with no users or no classes. The arithmetic is over natural numbers, so truncated subtraction implements the positive part. No signed underflow is assumed in the cost model.

[LZGainStudy](../Experiments/LZGainStudy.lean) records the checks in [LZGain](Data/LZGain.csv). Reproduce with `lake exe BrotliFileStudy LZGain | cmp - Research/Data/LZGain.csv`.
