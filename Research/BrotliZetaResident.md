# Equality of resident and simultaneous coverage tables

[ResidentCounts](../RCompress/Formats/Brotli/Snapshots/Order/ResidentCounts.lean) combines the overwrite result with the prior layer contract. A clear-bit slot stays at its already correct encoding, and a set-bit slot gets the simultaneous value. Array equality transfers direct-count correctness to the resident schedule. The exact-codec premise is important when untouched cells bypass an encode and decode operation.

For N = 2^n, the resident plan can retain N counter positions across all stages. A double-buffer plan with at least one pass reserves 2N, and with no pass it needs N. Both require n stage boundaries in the schedule. These counts exclude the input masks, optimizer, temporary registers, array headers, and testing harness. A more parallel plan can trade extra memory for easier independent loads.

[MOUniformStudy](../Experiments/MOUniformStudy.lean) compares arrays at every step and reconstructs both endpoints for three page populations at each tested alphabet. [MOUniform](Data/MOUniform.csv) includes the two slot budgets. Reproduce with `lake exe ZetaLayersStudy MOUniform | cmp - Research/Data/MOUniform.csv`.
