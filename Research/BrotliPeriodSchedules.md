# Stable promotion and per-length setup frontiers

[PeriodSavings](../RCompress/Formats/Brotli/Snapshots/Order/PeriodSavings.lean) promotes an indicated subset of a complete list by stable filtering. This preserves all entries, allowing an arbitrary predictor to change the visit schedule without sacrificing attainable price. Each promotion evaluates its predicate twice per unit. The unscheduled increasing list pays zero promotion tests.

| Schedule | Extra predicate evaluations | Paid units | Calls | Optimizer cells | Predecessors |
|---|---|---|---|---|---|
| Increasing | 0 | 166 | 200 | 348,784 | 2,538,840 |
| Dyadic first | 3,334 | 163 | 195 | 348,696 | 2,539,124 |
| Units 3 through 8 first | 3,334 | 164 | 199 | 347,944 | 2,535,416 |
| Odd units 3 through 9 first | 3,334 | 165 | 200 | 348,056 | 2,535,816 |

The aggregate assumes one use of each row. Fewer calls can still mean more comparisons because alphabet sizes differ. All schedules paid ten searches on the largest alphabet. The short and odd intervals were exploratory choices inspected on this same corpus, so there is no held-out predictor claim.

[MQEvaluateStudy](../Experiments/MQEvaluateStudy.lean) reports a separate frontier for each word length using predicate evaluations, paid offers and calls. For a fixed row the cell and predecessor charges are fixed multiples of calls. The counts do not price the implementation of different predicates equally in hardware. [MQEvaluate](Data/MQEvaluate.csv) retains ties and every dominated result. Reproduce with `lake exe ScreenTotalsStudy MQEvaluate | cmp - Research/Data/MQEvaluate.csv`.
