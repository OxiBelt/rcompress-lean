# The best directory-probe budget for the two join directions

[ProbeBudget](../RCompress/Formats/Shared/Search/ProbeBudget.lean) proves the sum of min(W,Tj) for population W and class sizes Tj. The rows partition the transform array, so this sum is at most its length. A valid Shared Brotli dictionary limits that length to 255. A separate bound applies after affix rejection.

These are logical probes after construction with unit probe price. The result excludes precomputation, key formation, affix checks, collisions and different lookup costs. [LWCostStudy](../Experiments/LWCostStudy.lean) records full products, uniform directions, mixed choices and affix-filtered counts separately in [LWCost](Data/LWCost.csv). At 32,768 words and 255 transforms the full relation has 8,355,840 possible pairs. That number is not the cost of an ascending scan on an early hit. Reproduce with `lake exe BrotliSearchStudy LWCost | cmp - Research/Data/LWCost.csv`.
