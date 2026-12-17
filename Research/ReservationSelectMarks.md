# A conservative packed admission test

[MarkComparison](../RCompress/Algorithms/Reservation/MarkComparison.lean) accepts a packed request when floor(L/64)+1 words and 2L probes fit the specified limits. This bound covers both the solved and refused branches. Otherwise the implementation uses the dense solver. These limits govern the packed alternative. They do not imply that a fallback table fits a shared global memory quota. A hard-cap interface should separately authorize fallback or return a distinct resource outcome.

[NPFrontStudy](../Experiments/NPFrontStudy.lean) compares ceilings and resource thresholds in [NPFront](Data/NPFront.csv), including one unit below each bound. No selected case exceeded either limit. The guard can miss a compact solution when L greatly exceeds the actual bill or when an early obstruction halts construction. The next candidate can check the bounds while advancing. Reproduce with `lake exe GrowthRanksStudy NPFront | cmp - Research/Data/NPFront.csv`.
