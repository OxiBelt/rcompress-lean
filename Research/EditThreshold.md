# Exact budget allocation from six counters

For each internal boundary selected for byte alignment,
first account for its mandatory source changes.
The [edit classification](EditBenefits.md) leaves at most
one additional decision at each boundary. The benefit is
a nonnegative number of bytes. For k extra source edits,
maximize total bytes saved. The cap on empty blocks is
per boundary and already included in each benefit. A common
cap on the **total number of inserted blocks** would be
a different problem with another resource coordinate.

## Independent optimization problem

For an ordered list X of gains, a sublist represents
the selected positions in their original order.
[Marginal.Attains](../RCompress/Core/Marginal.lean)
specifies all resulting values with at most k items.
This includes zero gains, identical values from distinct
positions, k = 0, and k greater than the list length.
Write F(k) for the maximum. For every nonnegative integer
threshold t the following upper bound holds.

    F(k) ≤ kt + S(t)
    S(t) = sum over g in X of max(0,g−t).

Each selected g contributes at most t plus its excess.
The excess term above allows even the unselected excesses.
To attain equality, take everything strictly above t,
and then just enough ties to fill the budget. If t = 0,
leave unused room rather than taking zeros.
[MarginalCut](../RCompress/Algorithms/MarginalCut.lean)
proves this when the number A(t) of gains strictly
above t is at most k and, for positive t, at least k
gains are at or above t. Process ties in input order.
The output is an executable Boolean mask of exactly the
input length. The optimal *value* does not depend on the
permutation. The returned positions do.

[GainBuckets](../RCompress/Algorithms/GainBuckets.lean)
builds one counter per positive value 9, 8, 7, 4, 2, 1.
[GainThreshold](../RCompress/Algorithms/GainThreshold.lean)
compares k against six cumulative counts from largest to
smallest. Use the first value where the count reaches k.
If no value reaches it, take t = 0. The quota at the
threshold is k−A(t). The theorem `minimum` gives equality
with the chosen bound and minimality among all such
bounds, even at thresholds outside the six bins.

## Exactly the information preserved by the curve

[GainQueries](../RCompress/Cost/GainQueries.lean)
evaluates F directly from the counters. Conversely,
consider all queries with no prior limit on k.
For each t, choose k = A(t). There are no unchosen
gains strictly above t. The optimum achieves

    S(t) = F(A(t)) − t A(t).

The upper bound therefore implies that two lists
giving identical answers for every budget must have
identical surplus functions. Each first difference
S(t)−S(t+1) gives A(t). Each difference in successive
A values gives the count of the corresponding positive
gain. Thus equality of the six counts is **equivalent**
to equality of all budget answers on this domain.
No count of zeros or information about the order
can be inferred from the value queries.

[GainFront](../RCompress/Cost/GainFront.lean) proves the
exact Pareto criterion. Let m be the positive population.
An attainable point with j edits and value b is efficient
precisely when j ≤ m and b = F(j). For j through m
the successive gains are strictly positive. Every later
budget ties the value F(m). Return separate curves for
different input lists.

## Cross-checks

[ThresholdStudy](../ThresholdStudy.lean) enumerates the
ordered lists of length zero through five over all seven
values. An independent recursive oracle builds every
position subset by branching take before skip. It
maximizes savings and minimizes changes among ties.
The first occurrence of that optimum gives priority
to earlier positions. The [checks](Data/ThresholdCheck.txt)
cover 19608 lists, 579195 subsets and 133989 budget
choices, including the first cap exceeding each length.
The selected positions, counts, prices and direct
counter queries all matched. The formal value and
Pareto theorems do not require a particular winner on
a tie.

[Curves](Data/ThresholdCurve.csv) include a repeated-value
case and the 255 padding cases for each block cap.
Zeros include single-edit impossibilities already charged
to the base budget. Each row below is a separate
synthetic opportunity set. Comparing the final savings
alone ignores the different base costs and mandatory edits.

| Per-boundary block cap | Profitable edits | Maximum bytes saved |
|---:|---:|---:|
| 1 | 32 | 221 |
| 2 | 38 | 234 |
| 3 | 45 | 249 |

```bash
set -eo pipefail
lake build ThresholdStudy
lake exe ThresholdStudy --oracle | cmp - Research/Data/ThresholdCheck.txt
lake exe ThresholdStudy | cmp - Research/Data/ThresholdCurve.csv
```

## Handoff

Use `Marginal.train`, then `Bins.query` for any number
of prices. Use `Marginal.solve` when actual positions
are required. A port can compute the chosen threshold
once and then consume the ties during a second forward
pass. For t = 0 the remaining tie capacity is unused.
The algorithm assumes every gain lies in the proved
domain. The lower-level sublist upper bound is more
general than this histogram implementation.

The histogram scan needs one visit per boundary. Its six
counts sum to at most the number of boundaries. A query
needs a constant number of integer operations at this
fixed alphabet size. Generating a mask is linear again.
Model value storage separately from positions, the source
descriptors, and the mask. Deferring selection until the
end can increase latency. This proof establishes no
CPU timing or global optimum under cross-boundary
realignment or costs that depend on neighboring choices.
