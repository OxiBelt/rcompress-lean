# Moving sums through an ordering objective

[CountIntervals](../RCompress/Formats/Brotli/Snapshots/Order/CountIntervals.lean) proves finite sum exchange by list induction. The result lets the evaluator compute a page's contribution before aggregating over pages, or compute the aggregate contribution at each subset. Both evaluations must use the same permutation. Maximizing each page separately could assign contradictory labels.

The isolated-index identity handles an absent threshold by returning zero, including for an empty range. The staircase identity counts thresholds d below B such that w ≤ d, yielding B−w in natural arithmetic. Those are the bits saved compared with a width-B label.

[MNSumStudy](../Experiments/MNSumStudy.lean) cross-checks prefix expansion, component prices and a formula evaluating only the milestone prefixes in [MNSum](Data/MNSum.csv). Values and the numbers of indicator checks are separate columns. Reproduce with `lake exe OrderPagesStudy MNSum | cmp - Research/Data/MNSum.csv`.
