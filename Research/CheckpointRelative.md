# Bound discovery by the uncovered window

[RelativeBudget](../RCompress/Algorithms/Checkpoint/RelativeBudget.lean) uses the interval length formula min(command length, distance−available) with natural subtraction. More available bytes shrink each interval and cannot make a previously expired scan active. The earlier bounded-discovery theorem then caps attempted insertions by w−k. It counts repeated requests before any set deduplication and excludes the data structure cost of a single request.

[NFInsideStudy](../Experiments/NFInsideStudy.lean) uses repeated copies including empty token lists, varying actual continuation reaches through each policy window. [NFInside](Data/NFInside.csv) records strict insertion savings in 16,320 settings. No setting saves an inspection. This motivates a separate impossibility proof. Reproduce with `lake exe CheckpointScanStudy NFInside | cmp - Research/Data/NFInside.csv`.
