# Mask cardinalities from a multiplicative binomial count

[BitPopulation](../RCompress/Formats/Brotli/Snapshots/Order/BitPopulation.lean) halves the key interval at 2^n. In the lower half the added high bit is clear. In the upper half it contributes exactly one. Counting either half reduces the problem to the Pascal recurrence. The existing [staircase volume](../RCompress/Core/StairCount.lean) has the same recurrence and boundary values, with a direct arithmetic proof and an independent [mathlib check](../RCompress/Core/StairBinomial.lean).

This avoids deriving a table policy by running the full search. For the supported n ≤ 16, an exact count for rank r uses r multiplication and division steps. Larger theoretical inputs require integer arithmetic adequate for the intermediate product. A hard-coded table without the recurrence would require a separate agreement check.

[MOPascalStudy](../Experiments/MOPascalStudy.lean) builds a rank frequency array by scanning individual bits, compares reflected ranks, and checks direct predicates on smaller cases. See [MOPascal](Data/MOPascal.csv). Reproduce with `lake exe ZetaSetupStudy MOPascal | cmp - Research/Data/MOPascal.csv`.
