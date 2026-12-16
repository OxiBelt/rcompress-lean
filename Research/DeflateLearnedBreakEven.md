# Find the break-even support cost

Use the four operation counts from [early filtering](DeflateLearnedWork.md).
For each workload record additional probes P and savings V, I, C in
suffix visits, issued proposals and dominance comparisons. In an
additive model with nonnegative integer prices a, b, c, d, guarding
is no more expensive exactly when

```
a P ≤ b V + c I + d C
```

[LearnedBreakEven](../RCompress/Formats/Deflate/Learned/LearnedBreakEven.lean) derives this balance without signed subtraction by using the
three monotonicity results. It composes counts across positions.
For P positive, division gives the largest admissible a. If P is
zero the comparison itself still applies. To use rational weights,
multiply all prices by a common denominator before testing.

[JBillsStudy](../JBillsStudy.lean) rebuilds the two tables and computes the operations directly.
It checks both the quotient and its successor with weights (1,0,0),
(1,1,1) and (2,3,7) for V, I and C respectively. On input zero,
book two, depth sixteen the three maximum probe weights are 1, 4
and 19. The same input and depth with book four gives zero throughout.
Reproduce [JBills](Data/JBills.csv) with `lake exe JBillsStudy | cmp - Research/Data/JBills.csv`.

These are hypothetical prices. A port may reuse a cached width or
pay separately for a miss. The balance assumes identical omitted
costs. Refit the counts if two operations share a load or if branching
changes the rest of the parser.
