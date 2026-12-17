# Stronger filters weakly reduce solver calls

[FilterDominance](../RCompress/Formats/Brotli/Snapshots/Order/FilterDominance.lean) relates corresponding scan states by equality of the proposed layout and an ordering on both solved offers and solver calls. At the next period both sides see the same incumbent price. A rejection under the weaker bound implies a rejection under the stronger bound. If both solve, the same terminal trace controls the increments. A one-sided solve can only increase the weaker side's counts.

There is no parallel monotonicity result for the cost of evaluating a bound. Computing half the independent estimate as a weakened comparison consumes the full support scan and was unhelpful here. A useful filter should avoid enough downstream work to amortize its own construction.

[MQFewerStudy](../Experiments/MQFewerStudy.lean) compares zero, half and full estimates. [MQFewer](Data/MQFewer.csv) reports per-workload changes against the preceding profile. Reproduce with `lake exe ScreenTotalsStudy MQFewer | cmp - Research/Data/MQFewer.csv`.
