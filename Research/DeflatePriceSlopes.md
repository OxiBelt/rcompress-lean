# Shape of a zero-run price column

Fix the three short prices. Sum the minimum command
prices over all maximal zero runs in a header. Denote
the resulting optional total by F(i) at long-symbol
price i, and write w for the total number of zero
positions and z for the number of zero runs. Price
zero disables symbol 18. Treat that answer separately.

[PriceCurves](../RCompress/Spec/PriceCurves.lean)
gives the envelope below as a reusable arithmetic
specification and proves closure under summing
independent runs. An infeasible part makes the sum
infeasible.

- A finite F(0) is at most 7w.
- F(1) through F(7) either all exist or are all absent.
- When enabled solutions exist, the six successive
  differences are nonnegative and weakly decreasing.
- For t = F(2)−F(1), we have 12t ≤ w+z,
  8t ≤ F(1), and F(1)+69t ≤ 7w.

## Derivation

Each feasible plan with k long commands has an
affine price with slope k throughout the enabled
range. At price zero the support itself can change.
An optimum at i+1 remains feasible at i. An optimum
at i+1 evaluated at both neighbors has sum twice
its middle price. Taking the minima at the neighbors
can only decrease the sum. This proves monotonicity
and discrete concavity, with ties allowed.

For one run of length n choose an optimum at price
one with k long commands. Then its price rises by k
when evaluated at two, so the minimum rises by at
most k. Each long contributes eight bits and covers
at least eleven zeros. The remaining short commands
can charge at most seven bits per covered position.
The resulting price is between 8k and 7n−69k.

For n ≥ 11, the all-long solution costs 8 ceil(n/138).
This implies 12k ≤ n+1. On shorter runs k is zero.
Add the inequalities to obtain the stated bounds.
[LongGradient](../RCompress/Cost/LongGradient.lean)
proves them for a single run. [LongConcavity](../RCompress/Cost/LongConcavity.lean)
and [ResponseSum](../RCompress/Algorithms/ResponseSum.lean)
lift them to the cached answers and the original
joint header price function.

## Workloads

Run `lake exe DZLocalStudy` to check the [sixteen
constructed inputs](Data/DZLocal.csv). Use
`.lake/build/bin/DZLocalStudy .research-cache/corpus/*.bin`
for the [eleven corpus inputs](Data/DZLocalCorpus.csv)
after [preparing the data](DynamicBooks.md).
Evaluate all 512 triples on each book. The tests check
availability and the price bounds
on the resulting eight-entry columns.

On the corpus the number of distinct columns per input
varied from eight to 267. Only one to fifteen different
sequences of increments occurred on any one input.
Across both groups the largest first increment was three.
This observation cannot justify a two-bit slope field.
The general calculation depends on zero positions and
run count, both of which can be much larger than in the
corpus examples.

An encoder can form one aggregate row per short-price
triple, release the per-run list, and reuse the row
throughout the remaining mandatory-field queries.
Charge the setup work when only a fraction of a row
is queried. A compact representation adds decoding
work on every read.
