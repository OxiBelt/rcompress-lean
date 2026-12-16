# An input-dependent guarantee across arbitrarily many cuts

[AccumulatedRisk](../RCompress/Formats/Zstd/Templates/Schedule/Robust/AccumulatedRisk.lean) applies the one-step guarantee to the actual remaining jobs. It initially charges an exact future plan from the committed exit. The induction hypothesis replaces that plan by the repeated online commitments at the cost of their reported risks. The last job group is solved exactly, so it contributes zero.

The result is a certificate a stream client can update as batches close. It is an upper bound. Worst-case continuations for different cuts need not be simultaneously attainable. For example, on the 36-block mixed input at horizon one the uniform bound is 490, the sum is 174 and the observed loss is eight.

[KRTotalStudy](../KRTotalStudy.lean) compares those three quantities for seven deterministic workloads in [KRTotal](Data/KRTotal.csv). Reproduce with `lake exe KRTotalStudy | cmp - Research/Data/KRTotal.csv`.
