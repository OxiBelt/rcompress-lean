# A simultaneous doubling pass for aligned masks

[SupportDouble](../RCompress/Formats/Brotli/Snapshots/Order/SupportDouble.lean) builds a fresh array with one destination per group. Every lane reads from the same prior level. Zero extension supplies any missing right-hand side. For G groups this uses G unions and at most 2G slot lookups per level, while a conventional double buffer keeps two arrays of G slots.

This is an abstract lane schedule. The result says which inputs each lane may read. It does not establish target instruction counts, vector alignment or a synchronization strategy across levels.

[MRStepStudy](../Experiments/MRStepStudy.lean) checks repeated passes against recursive construction and direct interval keys. [MRStep](Data/MRStep.csv) reports the number of destinations with a zero-extended right partner for the next merge. Reproduce with `lake exe RangeMasksStudy MRStep | cmp - Research/Data/MRStep.csv`.
