# Counting queries across every useful period

[DivisorEvents](../RCompress/Formats/Brotli/Snapshots/Order/DivisorEvents.lean) starts from the physical page count. At a nonempty length, unit u requires floor((L−1)/(8u))+1 pages. Nested natural division factors this into floor(M/u)+1. The identity counts all page support requests, even when the estimate already exceeds the incumbent before every page has been examined. The current estimator always finishes its fold.

These are logical group queries. A single query may use one or two stored masks. Solver re-evaluation, directory emission, and reward cache construction are separate. The formula would have to be adjusted for stopping early within one period.

[MSPageStudy](../Experiments/MSPageStudy.lean) sums direct ceilings, classifies reads, and checks the positive-pair count by nested loops on the smaller budgets. The last column in [MSPage](Data/MSPage.csv) marks larger unenumerated rectangles as unavailable. Reproduce with `lake exe RangeCountsStudy MSPage | cmp - Research/Data/MSPage.csv`.
