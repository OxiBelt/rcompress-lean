# An exact interface for returning only the smallest address

[OptionalMinimum](../RCompress/Formats/Shared/Search/OptionalMinimum.lean) relates an optional number to an arbitrary set of valid positions. For every budget k, the result is within k if and only if some member is within k. Quantifying over all budgets forces both attainment and minimality. No sentinel integer is reserved.

A left fold with an optional accumulator combines the alternatives. The law for monotone transformations is useful when converting a rank back to a mixed-radix ID. It allows proofs to range over all discarded matches without constructing them at run time.

[LWScoreStudy](../Experiments/LWScoreStudy.lean) records the checks in [LWScore](Data/LWScore.csv). Reproduce with `lake exe BrotliSearchStudy LWScore | cmp - Research/Data/LWScore.csv`.
