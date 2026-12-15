# Searching the history threshold

## A decision query

For a fixed validated parse, menu and nonnegative fee, ask for
**any** independent program under a hard limit with **any** legal
schedule at price ≤ B. `Within` in [BudgetSearch](../RCompress/Algorithms/Waves/BudgetSearch.lean) is this existential
predicate. `affordable_iff` implements it using one mandatory
distance check and the rolling price scan on the maximal program.
`Within.mono` follows by schedule transport. Zero fees are allowed.
An infeasible schedule has no price, even at an arbitrarily high B.

Let L be the maximum original distance and H ≥ L the last limit
to consider. Search [L,H+1) with an artificial success at H+1.
This sentinel agrees with no valid answer and lets an empty menu
fail cleanly on a nonempty input. `find` characterizes every
threshold through H. The returned index is at most a candidate
limit exactly when that limit is feasible. No initial price query
at H is required. The code reuses the general bisection in
[PivotBisect](../RCompress/Algorithms/PivotBisect.lean).

## Work model

For n = H+1−L real query positions, there are n+1 possible answers.
The probe bound is ⌈log₂(n+1)⌉. `Search.lower` constructs the
matching lower bound on worst-case tree height by intersecting
each node's possible cutoff interval with its two subintervals.
The decision model reveals only one bit per arbitrary query and
requires correctness for every monotone cutoff. It does not limit
an algorithm that sees the parse, can infer equal prices at nearby
indices or obtains an actual price from a probe. Each real probe
here can still traverse all the expanded bytes. Hoist the invariant
mandatory test and stop checks when implementing a repeated search.

## Evidence

[WSearchStudy](../WSearchStudy.lean) checks all 33,153 pairs of abstract width and cutoff for
widths 0 through 256 with a nonzero lower index. On five token
families, four menus and two fee bases, each of 36 budget answers
is compared to a scan of the [joint oracle](WaveRebaseOracle.md).
The short test matches use a minimum length of one in the shared
model with sufficient initial history. Across 1,440 queries,
793 are possible and bisection uses 4,818 probes. These counts
exclude the work to generate the oracle. Reproduce [WSearch](Data/WSearch.csv) with `lake exe WSearchStudy | cmp - Research/Data/WSearch.csv`.
