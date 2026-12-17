# Start a ring from the live array and its unused gap

[SeedSurface](../RCompress/Algorithms/Seeds/SeedSurface.lean) derives the initialization from the independently implemented one-byte writes. For an array of m live bytes and capacity w, positions below m contain source bytes. The rest are zero, the used count is m and the next write is m unless full, when it is zero. The proof reduces a single nonwrapping load to byte-slice placement, then eliminates both the old prefix and the overwritten zeroes. The degenerate empty capacity is handled separately.

A future implementation with uniquely owned storage may reuse the exact-sized array. Otherwise it can append the gap or generate final slots directly. Observable raw state includes the unused zeroes. Leaving them arbitrary would break equality for a caller that inspects storage.

[NEFillStudy](../Experiments/NEFillStudy.lean) compares all three fields to scalar execution in [NEFill](Data/NEFill.csv). The live and gap columns aggregate occupied and unused positions across starts, with 87,370 each. They describe the requested state, without charging construction. Reproduce with `lake exe SeedStartStudy NEFill | cmp - Research/Data/NEFill.csv`.
